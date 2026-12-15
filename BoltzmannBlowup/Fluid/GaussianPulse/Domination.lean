module

public import BoltzmannBlowup.Fluid.GaussianPulse.Absorption
public import BoltzmannBlowup.Fluid.Gain.Radial

/-!
# A geometric majorant for velocity integrals

For (3.4)–(3.5) (`eq:pulse`, `eq:free`) every fixed polynomial loss
in a Gaussian shell admits a joint geometric and velocity bound on
local sets before the focus. The argument works for the signed and
positive terms as well as their sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε T t δ : ℝ}

/-- On the shell the Gaussian makes any fixed powers summable in $n$
and gives any desired order of decay in velocity. -/
theorem geometric_bound (hε : 0 < ε) (ht : t < T) (hδ : 0 < δ)
    (a R : ℝ) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ n x v, ‖x‖ ≤ R → velocity ε n / 2 ≤ ‖v‖ →
      sc n a * Real.exp (-δ * ‖Y ε T t x v‖^2) ≤
        C * radius n * bracket v ^ (-(k:ℝ)) := by
  obtain ⟨C,hC,h⟩ := absorb hε ht hδ (a+1) R k
  refine ⟨C,hC,fun n x v hx hv => ?_⟩
  have h₁ := h n x v hx hv
  have hp := bracket_pos v
  have hr := sc_pos n 1
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, radius, ← sc_inv, ← div_eq_mul_inv,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ hr]
  rw [← sc_mul] at h₁
  convert h₁ using 1
  ring

/-- The correction before the Gaussian is bounded by its height. -/
theorem correction_le (d : ℝ) (n : ℕ) (p : Phase) :
    correction d n p ≤ sc n (-d) * (speed n ^ 3)⁻¹ := by
  have hp := speed_pos n
  have hr := sc_nonneg n (-d)
  have hz := ζ_nonneg (‖p.2‖ / speed n)
  have h₁ : shape n p.1 p.2 ≤ 1 := by
    have h (a : ℝ) : ((1+a^2)^12)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    unfold shape
    exact (mul_le_of_le_one_right (by positivity) (h _)).trans (h _)
  unfold correction
  exact (mul_le_of_le_one_right (by positivity) h₁).trans
    (mul_le_of_le_one_right (by positivity) (ζ_le_one _))

/-- Uniform two-sided control by the positive part after weighting. -/
theorem profile_control {S : Packets} (hS : Slow S) {d : ℝ} (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ p : Phase, positivePart d n p / 2 ≤ profile S d n p ∧
      profile S d n p ≤ 2 * positivePart d n p := by
  filter_upwards [lower hS hd, dominates hS hd] with n hl hu
  rintro ⟨y,z⟩
  refine ⟨hl _,?_⟩
  have hp := positivePart_nonneg d n (y,z)
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (hu y z)).2
    (show 0 ≤ gaussian n y from (Real.exp_pos _).le)
  simp only [profile, positivePart, signedPart] at hp ⊢
  linarith only [hp,h]

/-- Velocities in a nonzero summand are at least a fixed multiple
of the geometric speed. -/
theorem shell_lower_speed {S : Packets} {n : ℕ} {d : ℝ} (hε : 0 < ε)
    (hn : ∀ p : Phase, positivePart d n p / 2 ≤ profile S d n p ∧
      profile S d n p ≤ 2 * positivePart d n p) {x v : Vel}
    (h : shell ε T S d n t x v ≠ 0) :
    velocity ε n / 2 ≤ ‖v‖ := by
  let p := chart ε T n t x v
  have hh : ζ (‖p.2‖ / speed n) ≠ 0 := by
    intro hz
    obtain ⟨hl,hu⟩ := hn p
    have he : positivePart d n p = 0 := by rw [positivePart,correction,hz,mul_zero,zero_mul,mul_zero]
    rw [he] at hl hu
    exact h (mul_eq_zero_of_right _ (show profile S d n p = 0 from by linarith))
  have hl := (ζ_support hh).1
  change speed n / 2 ≤ ‖(radius n / ε) • v‖ at hl
  have hr := radius_pos n
  rw [norm_smul_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hε] at hl
  rw [velocity_eq]
  field_simp
  linarith

/-- The product of a geometric sequence and a velocity majorant bounds
the shells on any bounded position set at an earlier time. -/
theorem shell_dominated {S : Packets} (hS : Slow S) (hε : 0 < ε)
    {d : ℝ} (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ t T x v, 0 ≤ shell ε T S d n t x v ∧
      (shell ε T S d n t x v ≠ 0 → velocity ε n / 2 ≤ ‖v‖) ∧
      shell ε T S d n t x v ≤
        (1 / ε)^3 * 2 * (sc n (-d) * Real.exp (-‖Y ε T t x v‖^2)) := by
  filter_upwards [profile_control hS hd] with n hn
  intro t T x v
  have hr := radius_pos n
  have hg : 0 ≤ gaussian n (chart ε T n t x v).1 := (Real.exp_pos _).le
  obtain ⟨hl,hu⟩ := hn (chart ε T n t x v)
  refine ⟨mul_nonneg (by positivity) ((div_nonneg (positivePart_nonneg _ _ _)
    (by norm_num : (0:ℝ) ≤ 2)).trans hl), shell_lower_speed hε hn, ?_⟩
  have hc := (correction_le d n (chart ε T n t x v)).trans
    (mul_le_of_le_one_right (sc_nonneg _ _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_speed n))))
  have hp := hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hg)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [gaussian_chart] at hp
  unfold shell
  have hn' : (radius n / ε)^3 ≤ (1 / ε)^3 := by
    gcongr
    exact radius_le_one n
  have hl' : 0 ≤ profile S d n (chart ε T n t x v) :=
    (div_nonneg (positivePart_nonneg _ _ _) (by norm_num)).trans hl
  exact (mul_le_mul hn' hp hl' (by positivity)).trans_eq (by ring)

end BoltzmannBlowup.Fluid.GaussianPulse
