module

public import BoltzmannBlowup.Fluid.GaussianPulse.Basic

/-!
# Physical and packet scales of the Gaussian superposition

For (3.4) (`eq:pulse`) the speed and axial scales are fixed powers
of the inverse radius. The support of the velocity cutoff stays
strictly inside the shell of normalised radii $1/2$ and $4$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

/-- Transverse and axial derivative weight in the estimate after (3.6). -/
def profile12 (n : ℕ) (y z : Vel) : ℝ :=
  ((1 + ‖transverse z y‖^2)^6)⁻¹ * ((1 + (axial z y / axialScale n)^2)^6)⁻¹

/-- The exponent in the concentrating case is the smaller one. -/
theorem exponent_lower (b : Bool) : -(1:ℝ)/256 ≤ exponent b := by
  cases b <;> norm_num [exponent]

/-- The positive alternative has the larger exponent. -/
theorem exponent_upper (b : Bool) : exponent b ≤ (1:ℝ)/128 := by
  cases b <;> norm_num [exponent]

/-- Each spatial radius is positive. -/
theorem radius_pos (n : ℕ) : 0 < radius n := sc_pos _ _

/-- The largest radius is one. -/
theorem radius_le_one (n : ℕ) : radius n ≤ 1 := sc_le_one _ (by norm_num)

/-- The reciprocal spatial radius. -/
theorem radius_inv (n : ℕ) : (radius n)⁻¹ = sc n 1 := by simp [radius, sc_inv]

/-- The speed exceeds the unit scale. -/
theorem one_le_speed (n : ℕ) : 1 ≤ speed n := one_le_sc _ (by norm_num [speedPower])

/-- The packet speed is positive. -/
theorem speed_pos (n : ℕ) : 0 < speed n := sc_pos _ _

/-- The speed is at most the axial width. -/
theorem speed_le_axialScale (n : ℕ) : speed n ≤ axialScale n :=
  sc_le _ (by norm_num [speedPower, β])

/-- The axial scale is at least one. -/
theorem one_le_axialScale (n : ℕ) : 1 ≤ axialScale n :=
  (one_le_speed n).trans (speed_le_axialScale n)

/-- The axial width is positive. -/
theorem axialScale_pos (n : ℕ) : 0 < axialScale n := sc_pos _ _

/-- In the physical position variables the axial width is at most one. -/
theorem radius_mul_axialScale (n : ℕ) : radius n * axialScale n ≤ 1 := by
  rw [radius, axialScale, sc_mul]
  exact sc_le_one _ (by norm_num [β])

/-- Physical velocity scales are positive. -/
theorem velocity_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 < velocity ε n :=
  mul_pos hε (sc_pos _ _)

/-- The physical scale is the packet speed times ε divided by the radius. -/
theorem velocity_eq (ε : ℝ) (n : ℕ) :
    velocity ε n = ε * speed n / radius n := by
  rw [velocity, speed, radius, mul_div_assoc, sc_div, sub_neg_eq_add, add_comm speedPower]

/-- The shells eventually leave every bounded velocity set. -/
theorem velocity_top {ε : ℝ} (hε : 0 < ε) :
    Tendsto (velocity ε) atTop atTop :=
  (tendsto_sc (by norm_num [speedPower] : 0 < 1 + speedPower)).const_mul_atTop hε

/-- Nonnegativity of the radial cutoff. -/
theorem ζ_nonneg (s : ℝ) : 0 ≤ ζ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cutoff is bounded by one. -/
theorem ζ_le_one (s : ℝ) : ζ s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

/-- The cutoff is smooth. -/
theorem ζ_smooth : ContDiff ℝ ∞ ζ := by
  unfold ζ
  exact (Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞
    (fun r : ℝ => 2*r^2-1) by fun_prop)).mul (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun r : ℝ => 10-r^2) by fun_prop))

/-- The velocity cutoff equals one on the support of the signed lift. -/
theorem ζ_one {s : ℝ} (hl : 1 ≤ s) (hu : s ≤ 3) : ζ s = 1 := by
  unfold ζ
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]

/-- Support bounds with room on either side of the prescribed annulus. -/
theorem ζ_range {s : ℝ} (hs : 0 ≤ s) (h : ζ s ≠ 0) :
    2/3 < s ∧ s < 7/2 := by
  unfold ζ at h
  constructor
  · by_contra! h'
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul])
  · by_contra! h'
    exact h (by rw [Real.smoothTransition.zero_of_nonpos
      (show 10-s^2 ≤ 0 by nlinarith), mul_zero])

/-- Speed support in packet variables. -/
theorem ζ_support {z : Vel} {n : ℕ} (h : ζ (‖z‖ / speed n) ≠ 0) :
    speed n / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * speed n := by
  have hp := speed_pos n
  obtain ⟨hl,hu⟩ := ζ_range (div_nonneg (norm_nonneg _) hp.le) h
  constructor <;> linarith [(lt_div_iff₀ hp).mp hl, (div_lt_iff₀ hp).mp hu]

end BoltzmannBlowup.Fluid.GaussianPulse
