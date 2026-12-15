module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Sharp

/-!
# Velocity moments of a Gaussian pulse at the spatial origin

For `eq:pulse`, the axial ratio and the physical Gaussian involve the
different powers 2+κ−β and 1+κ of the dyadic scale. A velocity weight
of order m supplies a factor K^m / r^m. The outermost shells the
Gaussian allows can dominate high moments even after the cost of the
twenty-four inverse powers of the axial bracket.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

/-- Dyadic exponent of physical velocity and of the remaining time
at which the Gaussian begins to attenuate the shell. -/
def velocityPower : ℝ := 1 + speedPower

/-- Dyadic exponent of the time at which the axial weight starts to decay. -/
def axialPower : ℝ := 2 + speedPower - β

/-- Growth of the unattenuated m-th moment of one shell. -/
def growth (d m : ℝ) := velocityPower * m - d

/-- Growth of one shell after extracting the factor τ⁻²⁴ in the algebraic tail. -/
def residual (g : ℝ) := g - axialPower * 24

/-- Positive-growth exponent of the free moment away from the two
logarithmic transition orders. -/
def timePower (d m : ℝ) :=
  if growth d m < axialPower * 24 then growth d m / axialPower
  else 24 + residual (growth d m) / velocityPower

/-- Dimensionless flight ratio associated to a dyadic time exponent. -/
def ratio (a τ : ℝ) (n : ℕ) := τ * sc n a

/-- A real, nonnegative order of the absolute velocity moment. -/
def weighted (m : ℝ) (F : Gas) (t : ℝ) (v : Vel) := ‖v‖ ^ m * F t 0 v

/-- Moment of real order at the spatial origin. -/
def moment (m : ℝ) (F : Gas) (t : ℝ) := ∫ v, weighted m F t v

/-- The summands in the remaining-time variable. -/
def terms (ε T : ℝ) (S : Packets) (d m : ℝ) (τ : ℝ) (n : ℕ) :=
  moment m (shell ε T S d n) (T-τ)

/-- The moment of natural order uses the same convention as the focus trace. -/
theorem moment_nat (j : ℕ) (F : Gas) : moment (j:ℝ) F = FocusTrace.moment j F := by
  funext t
  simp only [moment,weighted,FocusTrace.moment,FocusTrace.weighted,Real.rpow_natCast]

/-- The two time exponents are positive and the axial power is larger. -/
theorem powers : 0 < velocityPower ∧ velocityPower < axialPower ∧ axialPower < 2 := by
  norm_num [velocityPower,axialPower,speedPower,β]

/-- The dyadic window of the axial profile is r^(371/192). -/
theorem axialPower_eq : axialPower = 371 / 192 := by norm_num [axialPower,speedPower,β]

/-- Positivity of the axial power. -/
theorem axial_pos : 0 < axialPower := powers.1.trans powers.2.1

/-- Flight ratio at a positive remaining time. -/
theorem ratio_pos (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : 0 < ratio a τ n :=
  mul_pos hτ (sc_pos _ _)

/-- The Gaussian flight ratio is the smaller of the two ratios. -/
theorem ratio_le {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ratio velocityPower τ n ≤ ratio axialPower τ n :=
  mul_le_mul_of_nonneg_left (sc_le _ powers.2.1.le) hτ.le

/-- Multiplying a dyadic shell by a power of a ratio and taking out the
time power shifts its growth exponent. -/
theorem ratio_shift (a τ g : ℝ) (n k : ℕ) :
    ratio a τ n ^ k * sc n (g-a*k) = τ^k * sc n g := by
  rw [ratio,mul_pow,sc_pow,mul_assoc,sc_mul,add_sub_cancel]

/-- Normalized shell conditions. The first pair applies at the axial
window and the second at the Gaussian window. The last estimate absorbs
arbitrary powers of the Gaussian argument. -/
structure Envelope (u : ℝ → ℕ → ℝ) (N : ℕ) (g c C : ℝ) : Prop where
  /-- Positive constant in the active shells. -/
  lower_pos : 0 < c
  /-- Positive upper constant. -/
  upper_pos : 0 < C
  /-- No cancellation between different shells. -/
  nonneg : ∀ τ > 0, ∀ n ≥ N, 0 ≤ u τ n
  /-- The unattenuated size. -/
  short_upper : ∀ τ > 0, ∀ n ≥ N, u τ n ≤ C * sc n g
  /-- The unattenuated lower estimate in the axial window. -/
  short_lower : ∀ τ > 0, ∀ n ≥ N, ratio axialPower τ n ≤ 1 →
    c * sc n g ≤ u τ n
  /-- Algebraic decay after the axial window. -/
  long_upper : ∀ τ > 0, ∀ n ≥ N, τ^24 * u τ n ≤ C * sc n (residual g)
  /-- Matching algebraic lower estimate up to the Gaussian window. -/
  long_lower : ∀ τ > 0, ∀ n ≥ N, 1/4 ≤ ratio axialPower τ n →
    ratio velocityPower τ n ≤ 1 → c * sc n (residual g) ≤ τ^24 * u τ n
  /-- Any further polynomial decay is available beyond the Gaussian window. -/
  far : ∀ k : ℕ, ∃ D > (0:ℝ), ∀ τ > 0, ∀ n ≥ N,
    τ^(2*k) * (τ^24 * u τ n) ≤ D * sc n (residual g - velocityPower * (2*k))

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
