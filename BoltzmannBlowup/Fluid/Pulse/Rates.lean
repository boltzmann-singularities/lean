module

public import BoltzmannBlowup.Fluid.Pulse.Narrow

/-!
# Summable rates in the data estimates

The strict inequalities between the exponents in `eq:data` allow a
common summable rate $2^{-nγ}$ for all estimates. For ordinary
derivatives of the initial data we use the position bound on each shell
as in `sec:perturbation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T d : ℝ}

/-- Geometric rate in the bounds on the data. -/
def rate (n : ℕ) := sc n (-γ)

/-- The common rate is positive. -/
theorem rate_pos (n : ℕ) : 0 < rate n := sc_pos _ _

/-- The common rate is summable. -/
theorem rate_sum : Summable rate := summable_sc (by norm_num [γ])

/-- Strict margin for either density exponent in the weight of order p. -/
theorem margin_value (hd : -(1:ℝ)/256 ≤ d) :
    power d 0 + (1+κ)*decayP ≤ -γ := by
  unfold power decayP κ γ
  linarith

/-- Strict margin for the bounded branch in an integrable velocity weight. -/
theorem margin_bounded :
    power (densityPower true) 0 + (1+κ)*(3+1/512) ≤ -γ := by
  norm_num [power, densityPower, κ, γ]

/-- The spatial gradient fits in the narrow weight of order q. -/
theorem margin_gradient (hd : -(1:ℝ)/256 ≤ d) :
    power d 1 + (1+κ)*decayQ ≤ -γ := by
  unfold power decayQ κ γ
  linarith

/-- Transported estimate with either the original or the improved exponent. -/
theorem Packets.value_rate (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    {j : ℝ} (hj : 0 ≤ j) (hm : power d 0 + (1+κ)*j ≤ -γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t x v,
      cell ε T S d n t x v ≤ C * rate n * narrow ε T j t x v := by
  obtain ⟨C,hC,h⟩ := S.value_bound hε T hd
  have hq := narrowCost_pos hε j
  refine ⟨C * narrowCost ε j, by positivity, fun n hn t x v => ?_⟩
  by_cases ha : cell ε T S d n t x v = 0
  · rw [ha]
    exact mul_nonneg (mul_nonneg (mul_pos hC hq).le (rate_pos n).le) (narrow_pos _ _ _ _ _ _).le
  exact ((le_abs_self _).trans (h n hn t x v)).trans
    ((active_of_cell ha).narrow_rate hε hj hC.le hm)

/-- Spatial coordinate derivatives in the transported weight. -/
theorem Packets.dx_rate (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ i t x v,
      |dx (cell ε T S d n) i t x v| ≤ C * rate n * narrow ε T decayQ t x v := by
  obtain ⟨C,hC,h⟩ := S.dx_bound hε T hd
  have hq := narrowCost_pos hε decayQ
  refine ⟨C * narrowCost ε decayQ, by positivity, fun n hn i t x v => ?_⟩
  by_cases ha : dx (cell ε T S d n) i t x v = 0
  · rw [ha, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_pos hC hq).le (rate_pos n).le) (narrow_pos _ _ _ _ _ _).le
  exact (h n hn i t x v).trans ((active_of_dx ha).narrow_rate hε
    (by norm_num [decayQ] : 0 ≤ decayQ) hC.le (margin_gradient hl))

/-- Boundedness of ordinary phase derivatives through order three. -/
theorem Packets.three_rate (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) {m : ℕ} (hm : m ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ p : Phase,
      ‖iteratedFDeriv ℝ m (Function.uncurry (cell ε T S d n 0)) p‖ ≤ C * rate n := by
  obtain ⟨C,hC,h⟩ := S.initial_bound hε T hd m
  have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  refine ⟨C,hC,fun n hn p => (h n hn p).trans (mul_le_mul_of_nonneg_left
    (sc_le _ ?_) hC.le)⟩
  unfold power κ γ
  linarith

/-- Trading inverse spatial lengths against the initial position yields
all ordinary phase derivatives with the exact polynomial loss. -/
theorem Packets.initial_rate (S : Packets) (hε : 0 < ε) (hT : 0 < T)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ x v,
      ‖iteratedFDeriv ℝ m (Function.uncurry (cell ε T S d n 0)) (x,v)‖ ≤
        C * rate n * (bracket x ^ m * narrow ε T decayP 0 x v) := by
  obtain ⟨C,hC,h⟩ := S.initial_bound hε T hd m
  have hq := narrowCost_pos hε decayP
  refine ⟨C * narrowCost ε decayP * (18/T)^m, by positivity, fun n hn x v => ?_⟩
  by_cases ha : iteratedFDeriv ℝ m (Function.uncurry (cell ε T S d n 0)) (x,v) = 0
  · rw [ha]
    have hv := narrow_pos ε T decayP 0 x v
    have hx := bracket_pos x
    have hr := rate_pos n
    exact le_trans (le_of_eq (norm_zero (E := Phase [×m]→L[ℝ] ℝ))) (by positivity)
  have hy := active_of_initial ha
  have hb := hy.narrow_rate hε (by norm_num [decayP] : 0 ≤ decayP) hC.le (margin_value hl)
  have hp := pow_le_pow_left₀ (sc_nonneg _ _) (hy.initial hε hT) m
  have he : power d m = power d 0 + 1 * (m:ℝ) := by unfold power; ring
  refine (h n hn (x,v)).trans ?_
  rw [he, ← sc_mul, ← sc_pow, ← mul_assoc]
  refine (mul_le_mul hb hp (pow_nonneg (sc_nonneg _ _) _)
    ((mul_nonneg hC.le (sc_nonneg _ _)).trans hb)).trans_eq ?_
  rw [mul_pow]
  unfold rate
  ring

/-- All commuting derivatives fit the original narrow weight. -/
theorem Packets.joint_rate (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ x v,
      ‖iteratedFDeriv ℝ m (transform ε T (cell ε T S d n) x v) 0‖ ≤
        C * rate n * narrow ε T decayP 0 x v := by
  obtain ⟨C,hC,h⟩ := S.joint_bound hε T hd m
  have hq := narrowCost_pos hε decayP
  refine ⟨C * narrowCost ε decayP, by positivity, fun n hn x v => ?_⟩
  by_cases ha : iteratedFDeriv ℝ m (transform ε T (cell ε T S d n) x v) 0 = 0
  · rw [ha]
    have hv := narrow_pos ε T decayP 0 x v
    have hr := rate_pos n
    exact le_trans (le_of_eq (norm_zero (E := Param [×m]→L[ℝ] ℝ))) (by positivity)
  exact (h n hn x v).trans ((active_of_joint ha).narrow_rate hε
    (by norm_num [decayP]) hC.le (margin_value hl))

end BoltzmannBlowup.Fluid.Pulse
