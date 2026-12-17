module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.FieldSimp

/-!
# The common radial integral in positive dimension

Theorem `radial_integral` integrates both powers entering `eq:line`
(2.1) in §2.1. The area is defined through the unit ball, and the
same result in dimension two applies in Remark 4 (Dimension two).
The proof directly integrates the powers before and after the
transition radius.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Uniform

variable {n : ℕ}

/-- Euclidean velocities in dimension n. -/
abbrev Vel (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The surface area in polar coordinates. -/
def area (n : ℕ) : ℝ := n * volume.real (Metric.ball (0 : Vel n) 1)

/-- The surface area factor times the integrals of the two powers. -/
def radialCost (n : ℕ) (a b : ℝ) : ℝ := area n * (1 / a + 1 / b)

/-- A radial majorant, with transition at M and exponents a−n and −b−n. -/
def radial (n : ℕ) (a b M r : ℝ) : ℝ := r ^ (a - n) * (M / max M r) ^ (a + b)

/-- The radial majorant is nonnegative. -/
theorem radial_nonneg (n : ℕ) (a b : ℝ) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) :
    0 ≤ radial n a b M r := by
  unfold radial
  positivity

/-- Inside the transition radius only the inner power remains. -/
theorem radial_inner (n : ℕ) (a b : ℝ) {M r : ℝ} (hM : 0 < M) (hr : r ≤ M) :
    radial n a b M r = r ^ (a - n) := by
  rw [radial, max_eq_left hr, div_self hM.ne', Real.one_rpow, mul_one]

private theorem radial_power (n : ℕ) (a b : ℝ) {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    r ^ (a - n) * (M / r) ^ (a + b) = M ^ (a + b) * r ^ (-b - n) := by
  rw [Real.div_rpow hM.le hr.le, show -b - n = (a - n) - (a + b) by ring,
    Real.rpow_sub hr (a - n) (a + b)]
  ring

/-- Bound the entire radial weight by its outer power. -/
theorem radial_le_outer {a b M r : ℝ} (hab : 0 ≤ a + b) (hM : 0 < M) (hr : 0 < r) :
    radial n a b M r ≤ M ^ (a + b) * r ^ (-b - n) := by
  rw [← radial_power n _ _ hM hr]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hM.le hr (le_max_right M r))
      hab) (Real.rpow_nonneg hr.le _)

private theorem radial_scalar (n : ℕ) [NeZero n] {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    IntegrableOn (fun r : ℝ => r ^ (n - 1) * radial n a b M r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * radial n a b M r) = (1 / a + 1 / b) * M ^ a := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let F := fun r : ℝ => r ^ (n - 1) * radial n a b M r
  have e₁ : EqOn F (fun r => r ^ (a - 1)) (Ioc 0 M) := by
    intro r hr
    have hp : 0 < r := hr.1
    change r ^ (n - 1) * radial n a b M r = r ^ (a - 1)
    rw [radial_inner n _ _ hM hr.2, ← Real.rpow_natCast, ← Real.rpow_add hp,
      Nat.cast_sub hn, Nat.cast_one]
    congr 1
    ring
  have e₂ : EqOn F (fun r => M ^ (a + b) * r ^ (-b - 1)) (Ioi M) := by
    intro r hr
    have hp : 0 < r := hM.trans hr
    change r ^ (n - 1) * radial n a b M r = M ^ (a + b) * r ^ (-b - 1)
    rw [radial, max_eq_right (le_of_lt hr), radial_power n _ _ hM hp,
      mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hp,
      Nat.cast_sub hn, Nat.cast_one]
    congr 2
    ring
  have h₁ : IntegrableOn F (Ioc 0 M) := by
    rw [integrableOn_congr_fun e₁ measurableSet_Ioc, integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff hM]
    linarith
  have h₂ : IntegrableOn F (Ioi M) := by
    rw [integrableOn_congr_fun e₂ measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -b - 1 < -1) hM).const_mul _
  have hd : Disjoint (Ioc 0 M) (Ioi M) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hu : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => (le_or_gt r M).imp_left (fun hr => ⟨h,hr⟩),
      fun h => h.elim And.left hM.trans⟩
  change IntegrableOn F _ ∧ (∫ r in Ioi (0 : ℝ), F r) = _
  rw [hu, integrableOn_union, setIntegral_union hd measurableSet_Ioi h₁ h₂,
    setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioi e₂,
    ← intervalIntegral.integral_of_le hM.le,
    integral_rpow (Or.inl (by linarith : -1 < a - 1)), sub_add_cancel, Real.zero_rpow ha.ne',
    sub_zero, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -b - 1 < -1) hM,
    sub_add_cancel, neg_div_neg_eq, ← mul_div_assoc, ← Real.rpow_add hM, add_neg_cancel_right]
  exact ⟨⟨h₁,h₂⟩, by ring⟩

/-- The exact radial integral for arbitrary positive dimension. -/
theorem radial_integral (n : ℕ) [NeZero n] {a b M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    Integrable (fun u : Vel n => radial n a b M ‖u‖) ∧
    (∫ u : Vel n, radial n a b M ‖u‖) = radialCost n a b * M ^ a := by
  have hd : Module.finrank ℝ (Vel n) = n := by simp [Vel]
  obtain ⟨hi, he⟩ := radial_scalar n ha hb hM
  rw [integrable_fun_norm_addHaar (volume : Measure (Vel n)) (f := radial n a b M),
    integral_fun_norm_addHaar (volume : Measure (Vel n)) (radial n a b M), hd]
  simp only [smul_eq_mul, nsmul_eq_mul, he]
  exact ⟨hi, by unfold radialCost area; ring⟩

/-- The surface area of the unit sphere in three dimensions. -/
theorem area_three : area 3 = 4 * Real.pi := by
  rw [area, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  push_cast
  ring

/-- The perimeter of the unit circle in the planar remark. -/
theorem area_two : area 2 = 2 * Real.pi := by
  rw [area, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  push_cast
  ring

end BoltzmannSoft.Uniform
