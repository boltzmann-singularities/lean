module

public import BoltzmannBlowup.Fluid.GaussianPulse.Comparison
public import BoltzmannBlowup.Fluid.Pulse.Observable

/-!
# Transport and velocity substitution for (3.4)

For the Gaussian `eq:pulse` the scale change is independent of
$K_n$. The identities `rho_shell` and `current_shell` cancel the
Jacobian. Only the first moment leaves a factor $r_n^{-1}$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε : ℝ}

/-- All the signed components are evaluated at admissible speeds
once the starting index is sufficiently large. -/
theorem admissible (S : Packets) : ∀ᶠ n in atTop, (S.P n).K₀ ≤ speed n := by
  filter_upwards [S.admissible] with n hn
  exact hn.trans (sc_le _ (by norm_num [speedPower,κ]))

/-- The whole incoming series travels along straight characteristics. -/
theorem series_free (ε T : ℝ) (S : Packets) (d : ℝ) (N : ℕ) (t : ℝ) (x v : Vel) :
    series ε T S d N t x v = series ε T S d N 0 (freeX ε (-t) x v) v := by
  have he : Y ε T t x v = Y ε T 0 (freeX ε (-t) x v) v := by
    unfold Y freeX
    rw [sub_zero, add_assoc, ← add_smul, ← add_div, neg_add_eq_sub]
  simp only [series,shell,chart,he]

/-- Recovery of the Gaussian in physical coordinates. -/
theorem gaussian_chart (ε T : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) :
    gaussian n (chart ε T n t x v).1 = Real.exp (-‖Y ε T t x v‖^2) := by
  simp only [gaussian, chart, smul_smul, radius, sc_mul, neg_add_cancel, sc_zero, one_smul]

/-- The flight takes the dimensionless form $y+s z$ in the packet. -/
theorem change_chart (hε : 0 < ε) (T : ℝ) (n : ℕ) (t : ℝ) (x z : Vel) :
    chart ε T n t x ((ε / radius n) • z) =
      (sc n 1 • x + clock T t n • z, z) := by
  have hr := radius_pos n
  have hs : sc n 1 * sc n 1 = sc n 2 := by rw [sc_mul]; norm_num
  have hz : radius n / ε * (ε / radius n) = 1 := by field_simp
  have ht : sc n 1 * ((T - t) / ε * (ε / radius n)) = clock T t n := by
    rw [clock, ← hs, div_eq_mul_inv ε, radius_inv]
    field_simp
  simp only [chart, Y, freeX, smul_add, smul_smul, show sc n (-1) = radius n from rfl, hz,
    one_smul, ht]

/-- The spatial density of each individual transported packet. -/
theorem rho_shell (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (n : ℕ)
    (t : ℝ) (x : Vel) :
    rho (shell ε T S d n) t x =
      massAt (profile S d n) (clock T t n) (sc n 1 • x) := by
  have hr := radius_pos n
  rw [rho, mass, integral_scale_back (div_pos hε hr)]
  have he : (radius n / ε)^3 = ((ε / radius n)^3)⁻¹ := by rw [← inv_pow, inv_div]
  simp only [shell, change_chart hε, integral_const_mul, smul_eq_mul, he,
    mul_inv_cancel_left₀ (by positivity : (ε / radius n)^3 ≠ 0)]
  rfl

/-- The factor ε⁻¹ of the physical current cancels the corresponding
velocity scale in the change of variables. -/
theorem current_shell (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (n : ℕ)
    (t : ℝ) (x : Vel) :
    current ε (shell ε T S d n) t x =
      sc n 1 • flux (profile S d n) (clock T t n) (sc n 1 • x) := by
  have hr := radius_pos n
  have he (z : Vel) :
      shell ε T S d n t x ((ε / radius n) • z) • ((ε / radius n) • z) =
        ((ε / radius n)^3)⁻¹ • (ε / radius n) •
          profile S d n (sc n 1 • x + clock T t n • z,z) • z := by
    rw [shell, change_chart hε, mul_smul, smul_comm _ (ε / radius n), ← inv_pow, inv_div]
  rw [current, integral_scale_back (div_pos hε hr)]
  simp only [he, integral_smul, smul_inv_smul₀ (by positivity : (ε / radius n)^3 ≠ 0)]
  rw [← mul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hε.ne', radius_inv]
  rfl

end BoltzmannBlowup.Fluid.GaussianPulse
