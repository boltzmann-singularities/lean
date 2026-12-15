module

public import BoltzmannBlowup.Fluid.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric scales in the superposition

The scales of `eq:pulse` and `eq:diff` in §§3 and 6 are all powers of
the same dyadic parameter. The additional exponent γ allows a slowly
growing compact transverse cutoff and absorbs constants of fixed orders
in the diagonal approximation. For the compact packets we use a
slightly smaller velocity exponent and bounded-branch density exponent.
This leaves the printed radius, time and density exponents of `eq:diff`
unchanged even after the transverse widening.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

/-- The power $2^{na}$, or $r_n^{-a}$ in the manuscript. -/
def sc (n : ℕ) (a : ℝ) : ℝ := ((2:ℝ)^n)^a

/-- Exponent of the velocity scale in packet coordinates. -/
def κ : ℝ := 7/512

/-- Exponent of the axial length of the positive correction. -/
def β : ℝ := 1/12

/-- Exponent of the transverse cutoff and of the diagonal constants. -/
def γ : ℝ := 1/1024

/-- Time exponent in the detection of a singularity at zero velocity. -/
def α : ℝ := 2 + κ - β

/-- The two density exponents of §3. -/
def densityPower (bounded : Bool) : ℝ := if bounded then 2045/262144 else -1/256

/-- The lower of the two exponents. -/
theorem densityPower_lower (bounded : Bool) : -(1:ℝ)/256 ≤ densityPower bounded := by
  cases bounded <;> norm_num [densityPower]

/-- The upper of the two exponents. -/
theorem densityPower_upper (bounded : Bool) : densityPower bounded ≤ (1:ℝ)/128 := by
  cases bounded <;> norm_num [densityPower]

/-- Positivity of the geometric factors. -/
theorem sc_pos (n : ℕ) (a : ℝ) : 0 < sc n a :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of the geometric factors. -/
theorem sc_nonneg (n : ℕ) (a : ℝ) : 0 ≤ sc n a := (sc_pos n a).le

/-- The scale of exponent zero. -/
@[simp] theorem sc_zero (n : ℕ) : sc n 0 = 1 := Real.rpow_zero _

/-- The scale of exponent one. -/
theorem sc_one (n : ℕ) : sc n 1 = (2:ℝ)^n := Real.rpow_one _

/-- Monotonicity in the exponent. -/
theorem sc_le (n : ℕ) {a b : ℝ} (h : a ≤ b) : sc n a ≤ sc n b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) h

/-- Geometric factors with nonnegative exponent are at least one. -/
theorem one_le_sc (n : ℕ) {a : ℝ} (h : 0 ≤ a) : 1 ≤ sc n a := by
  simpa only [sc_zero] using sc_le n h

/-- Geometric factors with nonpositive exponent are at most one. -/
theorem sc_le_one (n : ℕ) {a : ℝ} (h : a ≤ 0) : sc n a ≤ 1 := by
  simpa only [sc_zero] using sc_le n h

/-- Multiplication of two geometric factors. -/
theorem sc_mul (n : ℕ) (a b : ℝ) : sc n a * sc n b = sc n (a+b) :=
  (Real.rpow_add (by positivity : 0 < (2:ℝ)^n) a b).symm

/-- Division of two geometric factors. -/
theorem sc_div (n : ℕ) (a b : ℝ) : sc n a / sc n b = sc n (a-b) :=
  (Real.rpow_sub (by positivity : 0 < (2:ℝ)^n) a b).symm

/-- Inversion of a geometric factor. -/
theorem sc_inv (n : ℕ) (a : ℝ) : (sc n a)⁻¹ = sc n (-a) :=
  (Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^n) a).symm

/-- Raising a geometric factor to a real power. -/
theorem sc_rpow (n : ℕ) (a b : ℝ) : sc n a ^ b = sc n (a*b) :=
  (Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^n) a b).symm

/-- Raising a geometric factor to a natural power. -/
theorem sc_pow (n : ℕ) (a : ℝ) (m : ℕ) : sc n a ^ m = sc n (a*m) :=
  (Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)^n) a m).symm

/-- Geometric factor in terms of its ratio. -/
theorem sc_eq_pow (n : ℕ) (a : ℝ) : sc n a = ((2:ℝ)^a)^n := by
  rw [sc, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- The factor appearing in the scaled time variable. -/
theorem sc_two (n : ℕ) : sc n 2 = (4:ℝ)^n := by
  rw [sc_eq_pow]
  norm_num

/-- Addition of scale indices multiplies the corresponding factors. -/
theorem sc_add (n m : ℕ) (a : ℝ) : sc (n+m) a = sc n a * sc m a := by
  simp only [sc_eq_pow, pow_add]

/-- Positive powers diverge along the shells. -/
theorem tendsto_sc {a : ℝ} (ha : 0 < a) : Tendsto (fun n => sc n a) atTop atTop := by
  simp only [sc_eq_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) ha)

/-- Negative powers form summable sequences. -/
theorem summable_sc {a : ℝ} (ha : a < 0) : Summable (fun n => sc n a) := by
  simp only [sc_eq_pow]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)

/-- Negative powers converge to zero. -/
theorem tendsto_sc_zero {a : ℝ} (ha : a < 0) : Tendsto (fun n => sc n a) atTop (𝓝 0) :=
  (summable_sc ha).tendsto_atTop_zero

/-- A fixed multiplier may be absorbed into an arbitrarily small extra power. -/
theorem eventually_mul_sc_le {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n in atTop, C * sc n a ≤ sc n b := by
  filter_upwards [(tendsto_sc (sub_pos.mpr hab)).eventually (eventually_ge_atTop C)] with n hn
  simpa only [sc_mul, sub_add_cancel] using mul_le_mul_of_nonneg_right hn (sc_nonneg n a)

/-- The radius of the inner velocity shell eventually dominates every constant. -/
theorem tendsto_speed : Tendsto (fun n => sc n (1+κ)) atTop atTop :=
  tendsto_sc (by norm_num [κ])

/-- The constants in each finite approximation net fit below this scale eventually. -/
theorem tendsto_allowance : Tendsto (fun n => sc n γ) atTop atTop :=
  tendsto_sc (by norm_num [γ])

end BoltzmannBlowup.Fluid.Pulse
