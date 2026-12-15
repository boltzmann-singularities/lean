module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Variation
public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Radial
public import BoltzmannBlowup.Fluid.GaussianPulse.Angular

/-!
# Velocity integration of the paired correction

The angular estimate in §3.3 (`eq:free`) applies separately to the
vector-valued current and its linear-map-valued derivative. Both
estimates retain the minimum depending on the total width.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse Lift

private theorem angular_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C > (0:ℝ), ∀ {f : Vel → E} {n : ℕ} {y : Vel} {L : ℝ}, 0 ≤ L →
      (∀ w, f w ≠ 0 → 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4) →
      (∀ w, 1/2 ≤ ‖w‖ → ‖f w‖ ≤
        5616 * gain n L (bracket y) * ((1 + ‖transverse w y‖^2)^6)⁻¹ * ‖w‖) →
      ‖∫ w, f w‖ ≤ C * radialBound (axialScale n + L) y := by
  obtain ⟨C,hC,h⟩ := angular E
  refine ⟨C * (5616 * 4), by positivity, fun {f n y L} hL hs hf => ?_⟩
  have hg := gain_pos n hL (one_le_bracket y)
  let A := 5616 * 4 * gain n L (bracket y)
  refine (h (A := A) (K := 1) (y := y) (by unfold A; positivity) zero_lt_one ?_).trans_eq ?_
  · intro w hw
    obtain ⟨hl,hu⟩ := hs w hw
    refine ⟨hl, by rwa [mul_one], (hf _ hl).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ 5616 * gain n L (bracket y) * ((1 + ‖transverse w y‖^2)^6)⁻¹)).trans_eq ?_
    unfold A
    ring
  rw [radialBound, one_pow, mul_one]
  unfold A gain
  ring

private theorem weighted_range {n : ℕ} {L : ℝ} {y w : Vel}
    (h : weighted (difference n L) y w ≠ 0) : 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 :=
  difference_range (n := n) (L := L) (y := y) (w := w)
    (fun he => h (by rw [weighted, he, zero_smul]))

private theorem weighted_derivative_range {n : ℕ} {L : ℝ} {y w : Vel}
    (h : dy (weighted (difference n L)) y w ≠ 0) : 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 := by
  by_contra h'
  have he : (fun x => weighted (difference n L) x w) = 0 :=
    funext fun _ => not_ne_iff.mp fun hn => h' (weighted_range hn)
  exact h (by rw [dy, he, fderiv_zero]; rfl)

/-- Pointwise paired estimate for the current and its full spatial derivative. -/
theorem average_bound : ∃ C > (0:ℝ), ∀ n L, 0 ≤ L → ∀ y,
    ‖average (weighted (difference n L)) y‖ ≤ C * radialBound (axialScale n + L) y ∧
    ‖fderiv ℝ (average (weighted (difference n L))) y‖ ≤
      C * radialBound (axialScale n + L) y := by
  obtain ⟨C,hC,h⟩ := angular_bound Vel
  obtain ⟨D,hD,k⟩ := angular_bound (Vel →L[ℝ] Vel)
  refine ⟨C + D, by positivity, fun n L hL y => ?_⟩
  have hr := radialBound_pos (add_pos_of_pos_of_nonneg (axialScale_pos n) hL) y
  have hs := difference_sample n L
  rw [hs.weighted_sample.average_derivative]
  constructor
  · refine (h (f := weighted (difference n L) y) hL (fun _ => weighted_range) ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hr.le)
    intro w hw
    rw [weighted_norm]
    exact mul_le_mul_of_nonneg_right (difference_bound hL hw n y).1 (norm_nonneg _)
  · refine (k (f := dy (weighted (difference n L)) y) hL (fun _ => weighted_derivative_range)
      ?_).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hr.le)
    intro w hw
    exact (hs.weighted_derivative y w).trans
      (mul_le_mul_of_nonneg_right (difference_bound hL hw n y).2 (norm_nonneg _))

/-- The velocity-paired expression belongs to X with the sharp width power. -/
theorem average_X : ∃ C > (0:ℝ), ∀ n L, 0 ≤ L →
    MemX (average (weighted (difference n L))) ∧
      xNorm (average (weighted (difference n L))) ≤ C * (axialScale n + L)^(-(1:ℝ)/2) := by
  obtain ⟨C,hC,h⟩ := average_bound
  obtain ⟨D,hD,k⟩ := radialBound_X
  refine ⟨D * C, by positivity, fun n L hL => ?_⟩
  exact k hC.le (add_pos_of_pos_of_nonneg (axialScale_pos n) hL)
    (difference_sample n L).weighted_sample.average_smooth (h n L hL)

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
