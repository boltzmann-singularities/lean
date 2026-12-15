module

public import BoltzmannBlowup.Fluid.Pulse.CoreJet

/-!
# Physical coordinates of a transported shell

Here `cell` is the individual term of `eq:pulse` in physical position
and velocity. The dilated shell is compactly supported in phase space
at each time and is exactly transported. The identities for `chart`
will also be used for the change of variables in the current.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d : ℝ} {n : ℕ} {S : Packets} {x v : Vel}

/-- Physical velocity scale εK/r. -/
def velScale (ε : ℝ) (n : ℕ) : ℝ := ε * sc n (1+κ)

/-- Positive physical scale. -/
theorem velScale_pos (hε : 0 < ε) (n : ℕ) : 0 < velScale ε n := mul_pos hε (sc_pos _ _)

/-- Physical velocities of the shells escape every bounded set. -/
theorem velScale_top (hε : 0 < ε) : Tendsto (velScale ε) atTop atTop :=
  tendsto_speed.const_mul_atTop hε

/-- Coordinates (Y/r,rv/ε) in which the packet is stationary. -/
def chart (ε T : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) : Phase :=
  (sc n 1 • Y ε T t x v, (sc n (-1) / ε) • v)

/-- Formula for a single physical pulse. -/
def cell (ε T : ℝ) (S : Packets) (d : ℝ) (n : ℕ) : Gas :=
  fun t x v => (velScale ε n ^ 3)⁻¹ * core S d n (chart ε T n t x v)

/-- Region where the pulse and its derivatives may be nonzero. -/
def Active (ε T : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) : Prop :=
  chart ε T n t x v ∈ band n

/-- Smoothness of the change of phase variables. -/
theorem chart_smooth (ε T : ℝ) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (chart ε T n t)) := by
  unfold Function.uncurry chart Y freeX
  fun_prop

/-- Constancy of a pulse along the free trajectories. -/
theorem cell_free (ε T : ℝ) (S : Packets) (d : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) :
    cell ε T S d n t x v = cell ε T S d n 0 (freeX ε (-t) x v) v := by
  have he : Y ε T t x v = Y ε T 0 (freeX ε (-t) x v) v := by
    unfold Y freeX
    rw [sub_zero, add_assoc, ← add_smul, ← add_div, neg_add_eq_sub]
  simp only [cell, chart, he]

/-- Smoothness of physical phase slices. -/
theorem Ready.cell_smooth (hn : Ready S n) (ε T d t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (cell ε T S d n t)) :=
  (contDiff_const (c := (velScale ε n ^ 3)⁻¹)).mul
    ((hn.core_smooth d).comp (chart_smooth ε T n t))

/-- Positivity after the change of variables. -/
theorem Ready.cell_nonneg (hn : Ready S n) (hε : 0 < ε) (hd : d ≤ 1/128)
    (T t : ℝ) (x v : Vel) : 0 ≤ cell ε T S d n t x v :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (velScale_pos hε _).le _)) (hn.core_nonneg hd _)

/-- Every nonzero pulse value lies in the supporting band. -/
theorem active_of_cell (h : cell ε T S d n t x v ≠ 0) : Active ε T n t x v :=
  core_support (right_ne_zero_of_mul h)

/-- Outside the supporting band an entire neighbourhood vanishes. -/
theorem cell_eventually_zero (h : ¬Active ε T n t x v) :
    Function.uncurry (cell ε T S d n t) =ᶠ[𝓝 (x,v)] 0 := by
  have he := (core_eventually_zero (S := S) (d := d) h).comp_tendsto
    ((chart_smooth ε T n t).continuous.tendsto (x,v))
  filter_upwards [he] with p hp
  change core S d n (chart ε T n t p.1 p.2) = 0 at hp
  simp only [Function.uncurry, cell, hp, mul_zero, Pi.zero_apply]

/-- The normalised velocity w equals v divided by the physical scale. -/
theorem normal_chart (ε T : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) :
    normal n (chart ε T n t x v).2 = (velScale ε n)⁻¹ • v := by
  simp only [chart, normal, velScale, smul_smul, div_eq_mul_inv, ← mul_assoc,
    sc_mul, mul_inv_rev, sc_inv, show -κ + -1 = -(1+κ) by ring]

/-- Packet coordinates after substitution of a normalised velocity. -/
theorem chart_velocity (hε : 0 < ε) (T : ℝ) (n : ℕ) (t : ℝ) (x w : Vel) :
    chart ε T n t x (velScale ε n • w) =
      (sc n 1 • x + ((T-t) * sc n (2+κ)) • w, sc n κ • w) := by
  have h₁ : sc n 1 * ((T-t)/ε * velScale ε n) = (T-t) * sc n (2+κ) := by
    rw [velScale, ← mul_assoc ((T-t)/ε), div_mul_cancel₀ _ hε.ne', mul_left_comm, sc_mul]
    congr 2
    ring
  have h₂ : sc n (-1)/ε * velScale ε n = sc n κ := by
    rw [velScale, ← mul_assoc, div_mul_cancel₀ _ hε.ne', sc_mul, neg_add_cancel_left]
  simp only [chart, Y, freeX, smul_add, smul_smul, h₁, h₂]

end BoltzmannBlowup.Fluid.Pulse
