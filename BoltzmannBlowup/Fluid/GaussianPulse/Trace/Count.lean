module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Window

/-!
# How many shells remain active?

In the critical moment orders for `eq:pulse`, logarithmic growth
comes from counting all shells up to the first scale, or all shells
strictly between the two scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {a τ : ℝ} {n N : ℕ}

/-- Continuous shell count per unit of negative log time. -/
def steps (a : ℝ) : ℝ := (a * Real.log 2)⁻¹

/-- Positive rate of accumulation of shells. -/
theorem steps_pos (ha : 0 < a) : 0 < steps a :=
  inv_pos.mpr (mul_pos ha (Real.log_pos (by norm_num)))

/-- The Gaussian window advances strictly faster in shell count. -/
theorem steps_gap : steps axialPower < steps velocityPower := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (inv_lt_inv₀ (mul_pos axial_pos hl) (mul_pos powers.1 hl)).mpr
    (mul_lt_mul_of_pos_right powers.2.1 hl)

private theorem log_scale (a : ℝ) (n : ℕ) :
    Real.log (sc n (-a)) = -(n * (a * Real.log 2)) := by
  rw [sc,Real.log_rpow (by positivity),Real.log_pow]
  ring

/-- The last active index equals the continuous shell count up to rounding. -/
theorem Window.count (h : Window a τ n) (ha : 0 < a) :
    (n:ℝ) ≤ steps a * -Real.log τ ∧ steps a * -Real.log τ < (n:ℝ)+1 := by
  have hτ := (sc_pos _ _).trans h.next
  have hl := Real.log_le_log hτ h.current
  have hu := Real.log_lt_log (sc_pos _ _) h.next
  rw [log_scale] at hl
  rw [log_scale,Nat.cast_add,Nat.cast_one] at hu
  have hp := mul_pos ha (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [steps,inv_mul_eq_div,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

/-- The continuous count diverges on approach to the focus. -/
theorem count_top (T : ℝ) :
    Tendsto (fun t => -Real.log (T-t)) (𝓝[<] T) atTop := by
  have ht : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hs : Continuous (fun t => T-t) := by fun_prop
      simpa only [sub_self] using (hs.tendsto T).mono_left
        (nhdsWithin_le_nhds (s := Iio T))
    filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)

private theorem count_sub (m n : ℕ) : (n:ℝ) - m ≤ ((n-m:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast show n ≤ n-m+m by omega

/-- Number of shells in the unattenuated axial window, from below. -/
theorem Window.prefix (h : Window axialPower τ n)
    (hτ : (N:ℝ) ≤ steps axialPower / 2 * -Real.log τ) :
    steps axialPower / 2 * -Real.log τ ≤ ((n+1-N:ℕ):ℝ) := by
  refine le_trans ?_ (count_sub N (n+1))
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hτ,(h.count axial_pos).2]

/-- Number of shells after the axial window and before the Gaussian
cutoff, from below. -/
theorem Window.between {m : ℕ} (h : Window velocityPower τ n)
    (h' : Window axialPower τ m)
    (hτ : 1 ≤ (steps velocityPower - steps axialPower) / 2 * -Real.log τ) :
    (steps velocityPower - steps axialPower) / 2 * -Real.log τ ≤ ((n-m:ℕ):ℝ) := by
  refine le_trans ?_ (count_sub m n)
  linarith only [hτ,(h.count powers.1).2,(h'.count axial_pos).1]

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
