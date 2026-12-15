module

public import BoltzmannBlowup.Fluid.GainCompact.Square

/-!
# Bounded compact velocity data

For the compactness argument of Remark 4 after `sec:conclude`, fix
uniform bounds on amplitude and velocity support. This module collects
the resulting mass and energy bounds, the support bound on the gain,
and the localised dual test for its translated difference.
The main declarations are `confined_sign` and `signTest_mul`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

open Energy

/-- Volume of a closed ball in velocity space. -/
def size (R : ℝ) : ℝ := volume.real (closedBall (0 : Vel) R)

/-- Nonnegativity of the volume constant. -/
theorem size_nonneg (R : ℝ) : 0 ≤ size R := measureReal_nonneg

/-- A bounded measurable function supported on the specified closed ball. -/
structure Confined (B R : ℝ) (f : Vel → ℝ) : Prop where
  /-- Measurability on velocity space. -/
  meas : Measurable f
  /-- Uniform bound on the amplitude. -/
  bound : ∀ v, |f v| ≤ B
  /-- Vanishing outside the ball. -/
  outside : ∀ v, R < ‖v‖ → f v = 0

variable {B R : ℝ} {f : Vel → ℝ}

namespace Confined

/-- An admissible amplitude bound is nonnegative. -/
theorem nonneg (hf : Confined B R f) : 0 ≤ B := (abs_nonneg _).trans (hf.bound 0)

private theorem majorant (hf : Confined B R f) (v : Vel) :
    ‖f v‖ ≤ (closedBall (0 : Vel) R).indicator (fun _ => B) v := by
  by_cases h : ‖v‖ ≤ R
  · simpa [mem_closedBall, Set.indicator, h] using hf.bound v
  · simp [mem_closedBall, Set.indicator, h, hf.outside v (lt_of_not_ge h)]

private theorem majorant_int (B R : ℝ) :
    Integrable ((closedBall (0 : Vel) R).indicator (fun _ => B)) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)

/-- Bounded compact data are integrable. -/
theorem int (hf : Confined B R f) : Integrable f :=
  (majorant_int B R).mono' hf.meas.aestronglyMeasurable (ae_of_all _ hf.majorant)

/-- Bound for the absolute mass. -/
theorem mass_le (hf : Confined B R f) : (∫ v, |f v|) ≤ size R * B := by
  refine (integral_mono hf.int.abs (majorant_int B R) hf.majorant).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  rfl

/-- Squared L² bound. -/
theorem square (hf : Confined B R f) : SquareBound volume f (size R * B ^ 2) := by
  have hs : Confined (B ^ 2) R (fun v => f v ^ 2) := by
    refine ⟨hf.meas.pow_const _, fun v => ?_, fun v hv => by simp [hf.outside _ hv]⟩
    simpa only [abs_sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf.bound v) 2
  refine ⟨hf.meas, hs.int, ?_⟩
  simpa only [abs_sq] using hs.mass_le

/-- Energy conservation confines the output to twice the input radius. -/
theorem gain_outside (hf : Confined B R f) (v : Vel) (hv : 2 * R < ‖v‖) :
    Qplus f f v = 0 := by
  have hz (p : CollisionSpace) : QplusTerm f f v p = 0 := by
    let a := postV v p.1 p.2.val
    let b := postW v p.1 p.2.val
    have he : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖v‖ ^ 2 + ‖p.1‖ ^ 2 :=
      collision_energy _ _ _ (norm_eq_of_mem_sphere p.2)
    have hl : ‖v‖ ≤ ‖a‖ + ‖b‖ := by
      nlinarith only [he, sq_nonneg ‖p.1‖, norm_nonneg v, norm_nonneg a, norm_nonneg b,
        mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    change f a * f b = 0
    by_cases ha : R < ‖a‖
    · rw [hf.outside _ ha, zero_mul]
    · rw [hf.outside b (by linarith), mul_zero]
  simp only [Qplus, hz, integral_zero]

/-- A translated gain difference has uniformly bounded support for small shifts. -/
theorem difference_outside (hf : Confined B R f) {a : Vel} (ha : ‖a‖ < 1)
    (v : Vel) (hv : 2 * R + 1 < ‖v‖) : Qplus f f (v + a) - Qplus f f v = 0 := by
  have hl := norm_sub_le (v + a) a
  rw [add_sub_cancel_right] at hl
  rw [hf.gain_outside _ (by linarith), hf.gain_outside _ (by linarith), sub_self]

end Confined

/-- Real sign, set to zero on the zero set to retain the support bound. -/
def signTest (f : Vel → ℝ) (v : Vel) : ℝ :=
  if f v < 0 then -1 else if 0 < f v then 1 else 0

/-- A sign test on a bounded support has uniformly bounded absolute mass. -/
theorem confined_sign (hm : Measurable f) (hs : ∀ v, R < ‖v‖ → f v = 0) :
    Confined 1 R (signTest f) := by
  refine ⟨?_, ?_, fun v hv => by simp [signTest, hs v hv]⟩
  · exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const)
  · intro v
    unfold signTest
    split_ifs <;> norm_num

/-- Pairing with a sign test recovers the absolute value. -/
theorem signTest_mul (f : Vel → ℝ) (v : Vel) : f v * signTest f v = |f v| := by
  unfold signTest
  split_ifs with h h'
  · rw [abs_of_neg h, mul_neg_one]
  · rw [abs_of_pos h', mul_one]
  · rw [le_antisymm (not_lt.mp h') (not_lt.mp h), zero_mul, abs_zero]

end BoltzmannBlowup.Fluid.GainCompact
