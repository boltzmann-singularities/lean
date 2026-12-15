module

public import BoltzmannBlowup.Fluid.Gain.Estimates
public import BoltzmannBlowup.Fluid.Gain.Time

/-!
# Velocity masses of the weights in the iteration

Sections 4 and 5, `eq:mass` (4.2) and `eq:control` (5.3). We collect
the consequences for the transported envelope, the weight of the
spatial remainder and the weight of the differentiated solution.
`mass_spatial` retains the spatial decay needed for the remainder.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Regular (bracket_one)

namespace BoltzmannBlowup.Fluid.Gain

/-- The velocity envelope never exceeds two. -/
theorem envelope_le_two (ε T t : ℝ) (x v : Vel) : envelope ε T t x v ≤ 2 :=
  (envelope_le ε T t x v).trans (mul_le_of_le_one_right zero_le_two
    (decay_le_one (by norm_num [decayP]) _))

/-- The polynomial component is bounded by the full envelope. -/
theorem power_le_envelope (ε T t : ℝ) (x v : Vel) :
    bracket v ^ (-(9 : ℝ) / 2) ≤ envelope ε T t x v :=
  le_add_of_nonneg_left (narrow_pos _ _ _ _ _ _).le

/-- The narrow component of order p is bounded by the full envelope. -/
theorem narrow_le_envelope (ε T t : ℝ) (x v : Vel) :
    narrow ε T decayP t x v ≤ envelope ε T t x v :=
  le_add_of_nonneg_right (Real.rpow_nonneg (bracket_pos _).le _)

/-- Joint continuity of the narrow profile. -/
theorem continuous_narrow (ε T j : ℝ) :
    Continuous (fun p : ℝ × Phase => narrow ε T j p.1 p.2.1 p.2.2) := by
  have hb := bracket_contDiff.continuous
  unfold narrow Y freeX
  exact (Continuous.rpow_const (hb.comp continuous_snd.snd) (fun _ => Or.inl
    (bracket_pos _).ne')).mul
    (Continuous.rpow_const (hb.comp ((Continuous.rpow_const (hb.comp continuous_snd.snd)
      (fun _ => Or.inl (bracket_pos _).ne')).smul (by fun_prop)))
      (fun _ => Or.inl (bracket_pos _).ne'))

/-- Joint continuity of the transported envelope. -/
theorem continuous_envelope (ε T : ℝ) :
    Continuous (fun p : ℝ × Phase => envelope ε T p.1 p.2.1 p.2.2) :=
  (continuous_narrow _ _ _).add
    (Continuous.rpow_const (bracket_contDiff.continuous.comp continuous_snd.snd)
      (fun _ => Or.inl (bracket_pos _).ne'))

/-- The first and differentiated pulse both have an integrable time
majorant for their masses. -/
theorem narrow_mass_time {ε T j : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hj₀ : decayQ ≤ j) (hj : j < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (narrow ε T j t x)
        (C * timeWeight T t * bracket x ^ (-transportB)) := by
  obtain ⟨C, hC, hc⟩ := narrow_mass hε hT
    ((show transportB ≤ decayQ by norm_num [transportB, decayQ]).trans hj₀) hj
  refine ⟨C, hC, fun t ht hne x => ?_⟩
  refine (hc t ht hne x).enlarge ?_
  have hx := bracket_pos x
  rw [← velocityScale_pow hne, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scale_le_timeWeight hne hj₀) hC.le) (by positivity)

/-- The density bound for the difference in (5.4) retains spatial decay. -/
theorem mass_spatial {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (fun v => narrow ε T decayP t x v + broad (9 / 2) transportB x v)
        (C * timeWeight T t * bracket x ^ (-transportB)) := by
  obtain ⟨C, hC, hc⟩ := narrow_mass_time hε hT (show decayQ ≤ decayP by norm_num [decayQ, decayP])
    (by norm_num [decayP])
  obtain ⟨D, hD, hd⟩ := broad_mass transportB_pos.le
    (show 3 + transportB < 9 / 2 by norm_num [transportB])
  refine ⟨C + D, by positivity, fun t ht hne x => ?_⟩
  refine ((hc t ht hne x).add (hd x) (measurable_narrow _ _ _ _ _)).enlarge ?_
  rw [add_mul, add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hD.le (timeWeight_one hne)) (Real.rpow_nonneg (bracket_pos _).le _)) _

/-- A narrow profile and a polynomial tail above the mass threshold. -/
theorem mass_pair {ε T j m : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hj₀ : decayQ ≤ j)
    (hj : j < 3) (hm : 3 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (fun v => narrow ε T j t x v + bracket v ^ (-m))
        (C * timeWeight T t) := by
  obtain ⟨C, hC, hc⟩ := narrow_mass_time hε hT hj₀ hj
  obtain ⟨D, hD, hd⟩ := polynomial_mass hm
  refine ⟨C + D, by positivity, fun t ht hne x => ?_⟩
  refine ((hc t ht hne x).add hd (measurable_narrow _ _ _ _ _)).enlarge ?_
  rw [add_mul]
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg hC.le (timeWeight_nonneg _ _))
    (decay_le_one transportB_pos.le x)) (le_mul_of_one_le_right hD.le (timeWeight_one hne))

/-- Integrable-in-time density bound for the full envelope. -/
theorem mass_envelope {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (envelope ε T t x) (C * timeWeight T t) := by
  have h := mass_pair hε hT (show decayQ ≤ decayP by norm_num [decayQ, decayP])
    (by norm_num [decayP]) (show (3 : ℝ) < 9 / 2 by norm_num)
  unfold envelope
  simpa only [neg_div] using h

/-- Integrable-in-time density bound for the first derivative weight. -/
theorem mass_derivative {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (fun v => narrow ε T decayQ t x v + bracket v ^ (-(7 : ℝ) / 2))
        (C * timeWeight T t) := by
  simpa only [neg_div] using mass_pair hε hT (le_refl decayQ)
    (by norm_num [decayQ]) (show (3 : ℝ) < 7 / 2 by norm_num)

end BoltzmannBlowup.Fluid.Gain
