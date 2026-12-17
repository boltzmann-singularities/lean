module

public import BoltzmannSoft.Parameters
public import BoltzmannSoft.Data.IntegralTest

/-!
# Velocity integral for the fractional Sobolev estimate in §1.2

After rescaling the spatial Gaussian in the Fourier transform, the squared
norm is controlled by the velocity factor B(V)² D(V)^(2s*−3). The theorem
below proves integrability of this factor at the exact, real Sobolev index.

§1.2, `eq:datum` (1.2). Main declarations `sobolev_log_power`, `sobolev_weight_eq` and
`sobolev_weight_integrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannSoft

/-- Exact power of the logarithm in the denominator after spatial Fourier scaling. -/
def sobolevLogPower (k : Kernel) : ℝ :=
  2 * (9 / 10 : ℝ) - (1 / 24) * (2 * sobolevIndex k - 3)

/-- The worst possible logarithmic denominator still has exponent larger than one. -/
theorem sobolev_log_power (k : Kernel) : 47 / 40 ≤ sobolevLogPower k := by
  unfold sobolevLogPower
  linarith only [(datum_sobolev_powers k).2]

/-- Reduction of the critical velocity weight to the cubic borderline. -/
theorem sobolev_weight_eq (k : Kernel) (v : Vel) :
    profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3) =
      (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ sobolevLogPower k)⁻¹ := by
  have hV : 0 < bracket v := by unfold bracket; positivity
  have hL : 0 < Real.log (Real.exp 1 + bracket v) := by
    have h := Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1)
    exact Real.log_pos (by linarith only [h, hV])
  have hp : -(degree k * ((2 : ℕ) : ℝ)) + widthExponent k * (2 * sobolevIndex k - 3)
      = -(3 : ℝ) := by
    push_cast
    linarith only [(datum_sobolev_powers k).1]
  have hq : -((9 / 10 : ℝ) * ((2 : ℕ) : ℝ)) + 1 / 24 * (2 * sobolevIndex k - 3)
      = -sobolevLogPower k := by
    unfold sobolevLogPower
    push_cast
    ring
  unfold profile width
  rw [one_div, mul_inv, mul_pow, inv_pow, inv_pow,
    ← Real.rpow_mul_natCast hV.le, ← Real.rpow_mul_natCast hL.le,
    ← Real.rpow_neg hV.le, ← Real.rpow_neg hL.le,
    Real.mul_rpow (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul hV.le, ← Real.rpow_mul hL.le,
    mul_mul_mul_comm, ← Real.rpow_add hV, ← Real.rpow_add hL, hp, hq,
    Real.rpow_neg hV.le, Real.rpow_neg hL.le, Real.rpow_ofNat, mul_inv]

/-- Actual integrability at the prescribed fractional order, after the Fourier
estimate in §1.2 has reduced the squared norm to a single velocity integral. -/
theorem sobolev_weight_integrable (k : Kernel) :
    Integrable (fun v : Vel => profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3)) := by
  simp only [sobolev_weight_eq]
  exact integrable_critical_log (by linarith only [sobolev_log_power k])

end BoltzmannSoft
