module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Endpoint
public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Small

/-!
# Gaussian pulse tails and the first moment of the spatial maximum

The bounds after `eq:data` hold for the original series of `eq:pulse`
at the printed parameters. The shell comparison includes every finite
upper truncation containing the selected annulus. The last two results
give the velocity moments at the focus and at all other points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open Tail

variable {S : Packets} {ε T : ℝ}

/-- The lower bound after (3.6) in the original velocity variables. -/
theorem shell_lower (hS : Slow S) (hε : 0 < ε) (b : Bool) :
    ∀ᶠ N in atTop, ∀ n ≥ N, ∀ T t x v, Y ε T t x v = 0 →
      speed n ≤ radius n * ‖v‖ / ε → radius n * ‖v‖ / ε ≤ 3 * speed n →
      radius n ^ exponent b / 2 * bracket v ^ (-(3:ℝ)) ≤
        series ε T S (exponent b) N t x v ∧
      ∀ J, n < N+J → radius n ^ exponent b / 2 * bracket v ^ (-(3:ℝ)) ≤
        segment ε T S (exponent b) N J t x v := by
  filter_upwards [eventually_controls hS (exponent_upper b)] with N hN n hn T t x v hY hl hu
  have hx := hN.bracket_lower hε hn hY ⟨hl,hu⟩
  obtain ⟨hi,hf⟩ := hN.include_shell hε hn T t x v
  exact ⟨hx.trans hi,fun J hJ => hx.trans (hf J hJ)⟩

/-- The exact uniform velocity order, including lower bounds on the
incoming line at every sufficiently large velocity. -/
theorem sharp (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t, VelocityTail.Sharp ε T t (3 + exponent b / (1 + speedPower))
      (series ε T S (exponent b) N t) := by
  filter_upwards [eventually_controls hS (exponent_upper b)] with N hN t
  exact hN.sharp hε (order_range (exponent_lower b) (exponent_upper b)).1 T t

/-- The pointwise threshold includes equality. The integrated threshold
is lower by three dimensions and strict. -/
theorem thresholds (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t m,
      ((∃ C : ℝ, ∀ x v, bracket v ^ m * |series ε T S (exponent b) N t x v| ≤ C) ↔
        m ≤ 3 + exponent b / (1 + speedPower)) ∧
      ((∫⁻ v, peakValue m (series ε T S (exponent b) N t) v) ≠ ⊤ ↔
        m < exponent b / (1 + speedPower)) := by
  filter_upwards [sharp hS hε T b] with N hN t m
  exact ⟨(hN t).uniform_iff m,by simpa only [add_sub_cancel_left] using peak_finite_iff (hN t) m⟩

/-- Smallness as the lower cutoff advances holds exactly below the
pointwise threshold. In the bounded branch the excess over three is 1/130. -/
theorem small_weights (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) (m : ℝ) :
    (∀ δ > (0:ℝ), ∀ᶠ N in atTop, ∀ t x v,
      bracket v ^ m * |series ε T S (exponent b) N t x v| ≤ δ) ↔
    m < 3 + exponent b / (1 + speedPower) :=
  small_iff hS hε (exponent_upper b) (order_range (exponent_lower b) (exponent_upper b)).1 T m

/-- Divergence of the initial peak moment for both choices of d. -/
theorem peak (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, peakMoment (series ε T S (exponent b) N 0) = ⊤ := by
  filter_upwards [sharp hS hε T b] with N hN
  exact peak_top (hN 0) (order_range (exponent_lower b) (exponent_upper b)).2.le

/-- The same divergence with the real supremum inside the integral.
The supremum is measurable and is achieved at every velocity. -/
theorem maximum_moment (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t,
      Measurable (fun v => ⨆ x, series ε T S (exponent b) N t x v) ∧
      (∀ v, ∃ x, ∀ y, series ε T S (exponent b) N t y v ≤ series ε T S (exponent b) N t x v) ∧
      (∫⁻ v, ENNReal.ofReal (bracket v * (⨆ x, series ε T S (exponent b) N t x v))) = ⊤ := by
  obtain ⟨hd,hu⟩ := order_range (exponent_lower b) (exponent_upper b)
  filter_upwards [eventually_controls hS (exponent_upper b)] with N hN t
  have hmax := hN.maximum hε hd T t
  refine ⟨hN.measurable_max hε hd T t,fun v => ?_,?_⟩
  · obtain ⟨x,hx,_⟩ := hmax v
    exact ⟨x,hx⟩
  · refine Eq.trans ?_ (peak_top (hN.sharp hε hd T t) hu.le)
    rw [peak_eq]
    refine lintegral_congr (fun v => ?_)
    obtain ⟨x,hx,h⟩ := hmax v
    rw [h,Real.rpow_one,ciSup_eq_of_forall_le_of_forall_lt_exists_gt hx (fun _ hs => ⟨x,hs⟩)]

/-- A sharp integrability test for the unbracketed natural moments at
the spacetime focus, in the same notation as the nonlinear observations. -/
theorem central_moments (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ j : ℕ,
      (Integrable (FocusTrace.weighted j (series ε T S (exponent b) N) T 0) ↔
        (j:ℝ) < exponent b / (1 + speedPower)) ∧
      (FocusTrace.Infinite T j (series ε T S (exponent b) N) ↔
        exponent b / (1 + speedPower) ≤ (j:ℝ)) := by
  have hd := (order_range (exponent_lower b) (exponent_upper b)).1
  filter_upwards [eventually_controls hS (exponent_upper b)] with N hN j
  have h := hN.central_iff hε hd T j
  exact ⟨h,fun hi => le_of_not_gt (fun hj => hi.not_integrable (h.mpr hj)),hN.infinite hε hd T j⟩

/-- The finiteness and terminal divergence statements of the common trace
interface. The positive-growth natural moment orders agree on both sets
of packet parameters. -/
theorem trace_slices (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) :
    ∀ᶠ N in atTop,
      (∀ t ∈ Icc 0 T, ∀ x, t ≠ T ∨ x ≠ 0 → ∀ j ≤ 1,
        Integrable (FocusTrace.weighted j (series ε T S (exponent b) N) t x)) ∧
      (∀ j, 0 < FocusTrace.growth (densityPower b) j →
        FocusTrace.Infinite T j (series ε T S (exponent b) N)) := by
  filter_upwards [eventually_bounds hS hε hT b zero_lt_one,central_moments hS hε T b]
    with N hn hm
  refine ⟨fun _ _ _ hx j hj => finite_off_focus hn.1 hε hx j hj,fun j hj => (hm j).2.mpr ?_⟩
  cases b
  · exact (show exponent false / (1+speedPower) ≤ 0 by norm_num [exponent,speedPower]).trans
      (Nat.cast_nonneg _)
  · have hp : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (by
      rintro rfl
      norm_num [FocusTrace.growth,densityPower] at hj)
    exact (show exponent true / (1+speedPower) ≤ 1 by norm_num [exponent,speedPower]).trans
      (by exact_mod_cast hp)

end BoltzmannBlowup.Fluid.GaussianPulse
