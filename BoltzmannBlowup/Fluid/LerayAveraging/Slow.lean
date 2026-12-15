module

public import BoltzmannBlowup.Fluid.LerayAveraging.Mesh
public import BoltzmannBlowup.Fluid.LerayFlight.Acoustic

/-!
# Solenoidal probes of the velocity

In the acoustic system for Remark 4 of `sec:conclude`, the rapid
pressure term vanishes when the velocity test is solenoidal. Its
scalar pairing therefore satisfies the slow variation bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {U : ℝ} {W : Probe}

/-- Velocity moment with no pressure test. -/
def evaluate (w : Field) (W : Probe) (t : ℝ) :=
  ∑ i, ∫ x, w t x i * W i x

/-- The evaluation of a spatial probe is measurable in time. -/
theorem evaluate_meas (h : Acoustic e p u) (hU : 0 < U)
    (hw : ∀ i, Measurable (W i)) (n : ℕ) :
    AEStronglyMeasurable (evaluate (u n) W) (times U) := by
  have hm (i : Fin 3) : AEStronglyMeasurable
      (fun z : ST => u n z.1 z.2 i * W i z.2) (slab U) :=
    (h.velocity_meas n i U hU.le).mul (hw i).aestronglyMeasurable.comp_snd
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hm i).integral_prod_right'

/-- Absolute bounds for a fixed test hold at every nonnegative time. -/
theorem evaluate_bound (h : Acoustic e p u) (hw : ∀ i, Good (W i)) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ≥ (0:ℝ), |evaluate (u n) W t| ≤ B := by
  obtain ⟨C, hc, hb⟩ := h.energy
  let A (i) := ∫ x, W i x ^ 2
  have hi (i) : SquareBound volume (W i) (A i) :=
    .of_int (hw i).1.continuous.measurable
      ((hw i).1.continuous.memLp_of_hasCompactSupport (hw i).2).integrable_sq
  let B := ∑ i, Real.sqrt (C * A i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨B + 1, by positivity, fun n t ht => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  refine Finset.sum_le_sum fun i _ => Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact cauchy hc ((hb n t ht).2 i) (hi i)

/-- For a solenoidal test the acoustic pairing is a slow signal. -/
theorem solenoidal_slow (h : Acoustic e p u) (hU : 0 < U)
    (hw : ∀ i, Good (W i)) (hd : divergence W = 0) :
    Slow U (fun n => evaluate (u n) W) := by
  obtain ⟨B,hB,hb⟩ := evaluate_bound h hw
  refine ⟨evaluate_meas h hU (fun i => (hw i).1.continuous.measurable),
    ⟨B,hB,fun n t ht => hb n t ht.1⟩, ?_⟩
  have h0 : Good 0 := ⟨contDiff_const, HasCompactSupport.zero⟩
  have hd' : drive 0 = 0 := by
    funext i x
    simp [drive, Pressure.D, Regular.xDeriv]
  obtain ⟨δ,E,C,ht,hδ,hE,hi,hC,hv⟩ := h.static U hU _ W h0 hw
  refine ⟨δ,E,C,ht,hδ,hE,hi,hC,fun n a ha b hb hab => ?_⟩
  simpa [pairing, hd, hd', evaluate] using hv n a ha b hb hab

end BoltzmannBlowup.Fluid.LerayAveraging
