module

public import BoltzmannBlowup.Focused
public import BoltzmannBlowup.Sobolev.Hard

/-!
# Small kinetic energy and small critical Sobolev norm

In §1.1 (`sec:intro`) the initial energy can be made arbitrarily
small. In Remark 2 (`rem:sobolev`) this is observed for the H⁹ norm
when γ = 1. The amplitude in `small_amplitude` makes both quantities
small simultaneously at the critical exponent for every kernel.
-/

@[expose] public section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- One admissible amplitude makes the initial critical phase norm arbitrarily
small and keeps the kinetic energy arbitrarily small for all nonnegative times. -/
theorem small_amplitude (k : Kernel) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ SmallData.threshold ∧
      phaseSobolevNorm (sobolevIndex k) (fun z => datum k d z.1 z.2) < ε ∧
      ∀ t ∈ Ici (0 : ℝ),
        (∫ z : Vel × Vel, ‖z.2‖ ^ 2 * focused k d t z.1 z.2 ∂volume.prod volume) < ε := by
  let g := fun p : Vel × Vel => datum k 1 p.1 p.2
  let N := phaseSobolevNorm (sobolevIndex k) g
  let E := ∫ z : Vel × Vel, ‖z.2‖ ^ 2 * g z ∂volume.prod volume
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hE : 0 ≤ E :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (datum_pos one_pos k z.1 z.2).le
  let d := min SmallData.threshold (ε / (N + E + 1))
  have hd : 0 < d := lt_min SmallData.threshold_pos (by positivity)
  have hs : d ≤ SmallData.threshold := min_le_left _ _
  have hbound : d * (N + E + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he : (fun z : Vel × Vel => datum k d z.1 z.2) = fun z => d * g z := by
    funext z
    simp only [g, datum, one_mul, mul_assoc]
  refine ⟨d, hd, hs, ?_, ?_⟩
  · rw [he, (phase_sobolev_scale (datum_phase_sobolev k 1) hd.le).2]
    change d * N < ε
    linarith only [hbound, hd, mul_nonneg hd.le hE]
  intro t ht
  have h := ((focused_isMildFixedPoint k hd hs).conserved_global hd hs ht).2.2.2
  rw [h]
  have hw (z : Vel × Vel) : ‖z.2‖ ^ 2 * datum k d z.1 z.2 = d * (‖z.2‖ ^ 2 * g z) := by
    rw [show datum k d z.1 z.2 = d * g z from congrFun he z, mul_left_comm]
  simp only [hw, integral_const_mul]
  change d * E < ε
  linarith only [hbound, hd, mul_nonneg hd.le hN]

end BoltzmannBlowup
