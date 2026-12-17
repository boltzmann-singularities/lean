module

public import Landau.Data.Dyadic

/-!
# The three borderline weights in the datum

Section 1, after (1.2) (`eq:data`). The energy and squared derivative
tests in dimension three have logarithmic powers 3/2 and 5/4. We reuse
the dyadic bracket estimates of the Boltzmann development. The same
shells give a divergent lower bound on the freely focused Coulomb
coefficient. Main results are `integrable_energy_weight`,
`integrable_sobolev_weight`, `P_mul_D_sq_le_one` and
`not_integrable_coulomb_datum`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

private theorem quarter_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (L r ^ (1 / 4 : ℝ)) ^ n = L r ^ ((n : ℝ) / 4) := by
  rw [← Real.rpow_mul_natCast (L_pos hr.le).le]
  congr 1
  ring

private theorem B_eq {r : ℝ} (hr : 0 < r) :
    B r = 1 / (r ^ 2 * (L r ^ (1 / 4 : ℝ)) ^ 3) := by
  rw [B, quarter_pow hr]
  norm_num

/-- The critical two-derivative cancellation in (1.2). -/
theorem B_mul_D_sq {r : ℝ} (hr : 0 < r) :
    B r * D r ^ 2 = 1 / L r ^ (1 / 4 : ℝ) := by
  have hL := Real.rpow_pos_of_pos (L_pos hr.le) (1 / 4)
  rw [B_eq hr, D]
  field_simp

/-- The corresponding uniform bound, including the lower endpoint R = 1. -/
theorem B_mul_D_sq_le_one {r : ℝ} (hr : 0 < r) :
    B r * D r ^ 2 ≤ 1 := by
  rw [B_mul_D_sq hr]
  exact (one_div_le_one_div_of_le zero_lt_one
    (Real.one_le_rpow (one_le_L hr.le) (by norm_num : (0 : ℝ) ≤ 1 / 4))).trans_eq
    (one_div_one)

/-- The majorant for phase derivatives through second order is bounded. -/
theorem P_mul_D_sq_le_one (y v : Vel) : P y v * D (bracket v) ^ 2 ≤ 1 :=
  (mul_le_mul_of_nonneg_right (P_le_B y v) (sq_nonneg _)).trans
    (B_mul_D_sq_le_one (bracket_pos v))

/-- One spatial derivative multiplied by a velocity is also bounded. -/
theorem bracket_mul_B_mul_D {r : ℝ} (hr : 0 < r) :
    r * B r * D r = 1 / L r ^ (1 / 2 : ℝ) := by
  have hL := Real.rpow_pos_of_pos (L_pos hr.le) (1 / 4)
  have he : L r ^ (1 / 2 : ℝ) = (L r ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [quarter_pow hr]
    norm_num
  rw [he, B_eq hr, D]
  field_simp

/-- The majorant for the transport term is bounded even as s tends to zero. -/
theorem norm_mul_P_mul_D_le_one (y v : Vel) :
    ‖v‖ * P y v * D (bracket v) ≤ 1 := by
  have hp := D_pos (bracket_pos v)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_le_bracket v) (P_le_B y v) (P_pos y v).le (bracket_pos v).le)
      hp.le).trans ?_
  rw [bracket_mul_B_mul_D (bracket_pos v)]
  exact (one_div_le_one_div_of_le zero_lt_one
    (Real.one_le_rpow (one_le_L (bracket_pos v).le) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq
    (one_div_one)

/-- The spatial volume factor D⁻³ leaves a cubic critical weight for energy. -/
theorem energy_weight_eq {r : ℝ} (hr : 0 < r) :
    r ^ 2 * B r * D r ^ (-3 : ℤ) = (r ^ 3 * L r ^ (3 / 2 : ℝ))⁻¹ := by
  have hL := Real.rpow_pos_of_pos (L_pos hr.le) (1 / 4)
  have he : L r ^ (3 / 2 : ℝ) = (L r ^ (1 / 4 : ℝ)) ^ 6 := by
    rw [quarter_pow hr]
    norm_num
  rw [he, B_eq hr, show D r ^ (-3 : ℤ) = (D r ^ 3)⁻¹ by norm_num, D]
  field_simp

/-- The squared top derivative costs D⁴, leaving exactly one D after
the spatial change of variables. -/
theorem sobolev_weight_eq {r : ℝ} (hr : 0 < r) :
    B r ^ 2 * D r = (r ^ 3 * L r ^ (5 / 4 : ℝ))⁻¹ := by
  have hL := Real.rpow_pos_of_pos (L_pos hr.le) (1 / 4)
  have he : L r ^ (5 / 4 : ℝ) = (L r ^ (1 / 4 : ℝ)) ^ 5 := by
    rw [quarter_pow hr]
    norm_num
  rw [he, B_eq hr, D]
  field_simp

/-- The radial velocity integral controlling mass and energy converges. -/
theorem integrable_energy_weight :
    Integrable (fun v : Vel => bracket v ^ 2 * B (bracket v) * D (bracket v) ^ (-3 : ℤ)) := by
  simp only [energy_weight_eq (bracket_pos _)]
  exact integrable_critical_log (by norm_num : (1 : ℝ) < 3 / 2)

/-- The radial velocity integral controlling H² converges. -/
theorem integrable_sobolev_weight :
    Integrable (fun v : Vel => B (bracket v) ^ 2 * D (bracket v)) := by
  simp only [sobolev_weight_eq (bracket_pos _)]
  exact integrable_critical_log (by norm_num : (1 : ℝ) < 5 / 4)

/-- The harmonic lower bound on a velocity shell for the incoming tail. -/
theorem coulomb_shell_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (w : Vel), (2 : ℝ) ^ n ≤ ‖w‖ →
      ‖w‖ < (2 : ℝ) ^ (n + 1) →
        c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 ≤ ‖w‖⁻¹ * B (bracket w) := by
  let C := L 3 + Real.log 2
  have hl3 := L_pos (by norm_num : (0 : ℝ) ≤ 3)
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hC : 0 < C := add_pos hl3 hl2
  refine ⟨(18 * C)⁻¹, by positivity, ?_⟩
  intro n w hlo hhi
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hlo
  have hr := bracket_pos w
  have hl := L_pos hr.le
  have hR : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hhi
  have hb : bracket w ≤ 3 * (2 : ℝ) ^ n :=
    (bracket_le_one_add_norm w).trans (by linarith only [hR, hhi])
  have hlog : L (bracket w) ^ (3 / 4 : ℝ) ≤ C * ((n : ℝ) + 1) := by
    calc
      _ ≤ L (bracket w) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_L hr.le) (by norm_num)
      _ ≤ Real.log ((Real.exp 1 + 3) * (2 : ℝ) ^ n) := by
        rw [Real.rpow_one, L]
        apply Real.log_le_log (by positivity)
        linarith only [hb, mul_le_mul_of_nonneg_left hR (Real.exp_pos 1).le]
      _ ≤ _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        unfold C L
        unfold L at hl3
        linarith only [hl2, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl3.le]
  rw [B, ← one_div ‖w‖, one_div_mul_one_div]
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hhi.le (mul_le_mul (pow_le_pow_left₀ hr.le hb 2) hlog
      (by positivity) (by positivity)) (by positivity) (by positivity)))
  exact le_of_eq (by field_simp; ring)

/-- The velocity weight for the freely focused trace is non-integrable. -/
theorem not_integrable_coulomb_B :
    ¬ Integrable (fun w : Vel => ‖w‖⁻¹ * B (bracket w)) := by
  obtain ⟨c, hc, hs⟩ := coulomb_shell_lower
  exact not_integrable_of_shell_lower hc hs

/-- The nonnegative integral of |w|⁻¹fᵢₙ(−w,w) in §1 diverges at every
positive amplitude. -/
theorem not_integrable_coulomb_datum {ε : ℝ} (hε : 0 < ε) :
    ¬ Integrable (fun w : Vel => ‖w‖⁻¹ * datum ε (-w) w) := by
  intro hi
  apply not_integrable_coulomb_B
  have he (w : Vel) : ε⁻¹ * (‖w‖⁻¹ * datum ε (-w) w) = ‖w‖⁻¹ * B (bracket w) := by
    rw [datum, neg_add_cancel, P_zero_left, mul_left_comm _ ε, inv_mul_cancel_left₀ hε.ne']
  exact (hi.const_mul ε⁻¹).congr (Filter.Eventually.of_forall he)

end Landau
