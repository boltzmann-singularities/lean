module

public import BoltzmannBlowup.Fluid.Pulse.Cell

/-!
# Geometry of the phase support

The support estimates for `eq:data` imply a physical length bound,
a sharper transverse bound for the integrated norms, and escape in
velocity. At the initial time the velocity scale is controlled by the
position. This last property pays for the ordinary derivatives in
`sec:perturbation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d : ℝ} {n : ℕ} {S : Packets} {x v : Vel}

/-- The annular support in physical variables. -/
theorem Active.speed (h : Active ε T n t x v) (hε : 0 < ε) :
    velScale ε n / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * velScale ε n := by
  have hl := h.2.1
  have hu := h.2.2.1
  have hv := velScale_pos hε n
  rw [normal_chart, norm_smul_of_nonneg (inv_pos.mpr hv).le,
    ← div_eq_inv_mul, le_div_iff₀ hv] at hl
  rw [normal_chart, norm_smul_of_nonneg (inv_pos.mpr hv).le,
    ← div_eq_inv_mul, div_le_iff₀ hv] at hu
  exact ⟨by linarith, hu⟩

/-- Bracket control by the normalised speed. -/
theorem Active.bracket_upper (h : Active ε T n t x v) (hε : 0 < ε) :
    bracket v ≤ (1+4*ε) * sc n (1+κ) := by
  have hv := (h.speed hε).2
  unfold velScale at hv
  exact (bracket_le v).trans (by
    linarith only [hv, one_le_sc n (by norm_num [κ] : 0 ≤ 1+κ)])

/-- The support has axial scale rB. -/
theorem Active.length (h : Active ε T n t x v) : ‖Y ε T t x v‖ ≤ 8 * sc n (β-1) := by
  have ht : ‖sc n 1 • Y ε T t x v‖ ≤ 8 * sc n β := h.1
  rw [norm_smul_of_nonneg (sc_nonneg _ _), mul_comm, ← le_div_iff₀ (sc_pos _ _)] at ht
  rwa [← sc_div, ← mul_div_assoc]

/-- In particular there is a uniform bound on the flight endpoint. -/
theorem Active.length_le (h : Active ε T n t x v) : ‖Y ε T t x v‖ ≤ 8 :=
  h.length.trans (mul_le_of_le_one_right (by norm_num) (sc_le_one _ (by norm_num [β])))

/-- The support has transverse scale rR, where R is the slowly growing
transverse cutoff. -/
theorem Active.width (h : Active ε T n t x v) (hε : 0 < ε) :
    ‖Lift.transverse v (Y ε T t x v)‖ ≤ 8 * sc n (γ-1) := by
  let w := normal n (chart ε T n t x v).2
  have hw : 1/2 ≤ ‖w‖ := h.2.1
  have hp : ‖wedge w (sc n 1 • Y ε T t x v)‖ ≤ 2 * sc n γ := h.2.2.2
  rw [norm_wedge] at hp
  have hl : ‖Lift.transverse w (sc n 1 • Y ε T t x v)‖ ≤ 8 * sc n γ := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hw 2
    linarith only [hp, mul_le_mul_of_nonneg_right h₁
      (norm_nonneg (Lift.transverse w (sc n 1 • Y ε T t x v)))]
  unfold w at hl
  rw [normal_chart, transverse_smul (inv_pos.mpr (velScale_pos hε _)),
    transverse_smul_right, norm_smul_of_nonneg (sc_nonneg _ _),
    mul_comm, ← le_div_iff₀ (sc_pos _ _)] at hl
  rwa [← sc_div, ← mul_div_assoc]

/-- Large velocity is possible only at large initial position. -/
theorem Active.initial (h : Active ε T n 0 x v) (hε : 0 < ε) (hT : 0 < T) :
    sc n 1 ≤ 18 / T * bracket x := by
  have he : ‖(T/ε) • v‖ ≤ ‖Y ε T 0 x v‖ + ‖x‖ := by
    simpa only [Y, freeX, sub_zero, add_sub_cancel_left] using norm_sub_le (x + (T/ε) • v) x
  rw [norm_smul_of_nonneg (div_pos hT hε).le] at he
  have hs := mul_le_mul_of_nonneg_left (h.speed hε).1 (div_pos hT hε).le
  rw [velScale, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hε.ne'] at hs
  refine (sc_le n (by norm_num [κ] : 1 ≤ 1+κ)).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hT]
  linarith only [hs, he, h.length_le, norm_le_bracket x, one_le_bracket x]

/-- Bound on velocities, uniform over a bounded set of observation points. -/
theorem Active.local_velocity (h : Active ε T n t x v) (hε : 0 < ε) (ht : t < T)
    {R : ℝ} (hx : ‖x‖ ≤ R) : ‖v‖ ≤ (8+R) / ((T-t)/ε) := by
  have hc := div_pos (sub_pos.mpr ht) hε
  have he : ‖((T-t)/ε) • v‖ ≤ ‖Y ε T t x v‖ + ‖x‖ := by
    simpa only [Y, freeX, add_sub_cancel_left] using norm_sub_le (x + ((T-t)/ε) • v) x
  rw [norm_smul_of_nonneg hc.le] at he
  rw [le_div_iff₀ hc, mul_comm]
  exact he.trans (add_le_add h.length_le hx)

/-- Bound on positions at every fixed shell and time. -/
theorem Active.position (h : Active ε T n t x v) (hε : 0 < ε) :
    ‖x‖ ≤ 8 + |(T-t)/ε| * (4 * velScale ε n) := by
  have he : ‖x‖ ≤ ‖Y ε T t x v‖ + ‖((T-t)/ε) • v‖ := by
    simpa only [Y, freeX, add_sub_cancel_right] using
      norm_sub_le (x + ((T-t)/ε) • v) (((T-t)/ε) • v)
  rw [norm_smul, Real.norm_eq_abs] at he
  exact he.trans (add_le_add h.length_le (mul_le_mul_of_nonneg_left
    (h.speed hε).2 (abs_nonneg _)))

/-- Each finite shell is compactly supported in physical phase coordinates. -/
theorem cell_compact (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (n : ℕ) (t : ℝ) :
    HasCompactSupport (Function.uncurry (cell ε T S d n t)) := by
  let B := 4 * velScale ε n
  let C := 8 + |(T-t)/ε| * B
  refine HasCompactSupport.intro (isCompact_closedBall (0:Phase) (max C B)) ?_
  intro p hp
  by_contra h
  have ha := active_of_cell (show cell ε T S d n t p.1 p.2 ≠ 0 from h)
  apply hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (ha.position hε) (ha.speed hε).2

/-- Only finitely many shells can meet a bounded set of velocities. -/
theorem eventually_no_velocity (hε : 0 < ε) (T R : ℝ) :
    ∀ᶠ n in atTop, ∀ t x v, ‖v‖ ≤ R → ¬Active ε T n t x v := by
  filter_upwards [(velScale_top hε).eventually (eventually_gt_atTop (2*R))] with n hn
  intro t x v hv h
  linarith only [hn, hv, (h.speed hε).1]

/-- At any time before T only finitely many shells can contribute to the
moments on a bounded observation region. -/
theorem eventually_no_position (hε : 0 < ε) (ht : t < T) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ x v, ‖x‖ ≤ R → ¬Active ε T n t x v := by
  filter_upwards [eventually_no_velocity hε T ((8+R)/((T-t)/ε))] with n hn
  exact fun x v hx h => hn t x v (h.local_velocity hε ht hx) h

end BoltzmannBlowup.Fluid.Pulse
