module

public import Landau.Conventions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exterior radial powers in dimension three

Both Cauchy–Schwarz estimates in the exponent threshold are controlled
by powers on the exterior of a ball. Polar coordinates give the exact
integral, including its dependence on the splitting radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace Landau.Threshold

/-- Open exterior of a ball in three dimensions. -/
def exterior (a : ℝ) : Set Vel := {v | a < ‖v‖}

/-- The radial high-frequency or high-velocity domain is measurable. -/
@[measurability] theorem measurableSet_exterior (a : ℝ) : MeasurableSet (exterior a) :=
  measurableSet_lt measurable_const measurable_norm

/-- The low-frequency domain is its exact complement. -/
theorem compl_exterior (a : ℝ) : (exterior a)ᶜ = Metric.closedBall 0 a := by
  ext x
  simp [exterior, Metric.mem_closedBall]

/-- The closed ball has volume 4πa³/3. -/
theorem volume_low {a : ℝ} (ha : 0 ≤ a) :
    volume.real (Metric.closedBall (0 : Vel) a) = 4 * π / 3 * a ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  ring

/-- The exact integral of an integrable exterior power. -/
theorem exterior_rpow {p a : ℝ} (hp : p < -3) (ha : 0 < a) :
    IntegrableOn (fun x : Vel => ‖x‖ ^ p) (exterior a) ∧
      (∫ x in exterior a, ‖x‖ ^ p) = 4 * π / (-p - 3) * a ^ (p + 3) := by
  let f := (Ioi a).indicator fun r : ℝ => r ^ p
  have he : (exterior a).indicator (fun x : Vel => ‖x‖ ^ p) = fun x => f ‖x‖ := by
    ext x
    by_cases h : a < ‖x‖ <;> simp [f, exterior, h]
  have hr : EqOn (fun r => r ^ 2 * f r) ((Ioi a).indicator (fun r => r ^ (p + 2))) (Ioi 0) := by
    intro r h
    by_cases h' : r ∈ Ioi a
    · rw [indicator_of_mem h', Real.rpow_add (mem_Ioi.mp h), Real.rpow_two, mul_comm]
      unfold f
      simp only [indicator_of_mem h']
    · simp [f, h']
  have hdim : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = 4 * π / 3 := by
    have h := volume_low (a := 1) zero_le_one
    rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball] at h
    exact h.trans (by ring)
  have hpa : p + 2 < -1 := by linarith
  rw [← integrable_indicator_iff (measurableSet_exterior a),
    ← integral_indicator (measurableSet_exterior a), he,
    integrable_fun_norm_addHaar (volume : Measure Vel) (f := f),
    integral_fun_norm_addHaar (volume : Measure Vel) f, hdim, hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [integrableOn_congr_fun hr measurableSet_Ioi,
    integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr (Ioi_subset_Ioi ha.le), setIntegral_congr_fun measurableSet_Ioi hr,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha.le),
    integral_Ioi_rpow_of_lt hpa ha, show p + 2 + 1 = p + 3 by ring]
  refine ⟨integrableOn_Ioi_rpow_of_lt hpa ha, ?_⟩
  push_cast
  rw [show -p - 3 = -(p + 3) by ring, div_neg]
  ring

/-- Square integral and square-root norm for the high-frequency power. -/
theorem exterior_square {σ a : ℝ} (hσ : 3 / 2 < σ) (ha : 0 < a) :
    IntegrableOn (fun x : Vel => (‖x‖ ^ (-σ)) ^ 2) (exterior a) ∧
      √(∫ x in exterior a, (‖x‖ ^ (-σ)) ^ 2) =
        √(4 * π / (2 * σ - 3)) * a ^ (3 / 2 - σ) := by
  have he : (fun x : Vel => (‖x‖ ^ (-σ)) ^ 2) = fun x => ‖x‖ ^ (-2 * σ) := by
    ext x
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    congr 1
    push_cast
    ring
  obtain ⟨hi, hi'⟩ := exterior_rpow (show -2 * σ < -3 by linarith) ha
  rw [he, hi', show -(-2 * σ) - 3 = 2 * σ - 3 by ring]
  have hp : 0 < 2 * σ - 3 := by linarith
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (a ^ _),
    ← Real.rpow_mul ha.le, show (-2 * σ + 3) * (1 / 2) = 3 / 2 - σ by ring]
  exact ⟨hi, rfl⟩

end Landau.Threshold
