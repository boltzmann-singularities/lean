module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Coordinates
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Smooth
public import BoltzmannBlowup.Fluid.Pulse.Observable

/-!
# The paired integral on a fixed velocity ball

For `eq:free`, the change of variables $z=K w$ fixes the support of
the integrand. Reversing $w$ gives the same integral, so the current
can be written using the difference of the two axial functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse Lift

/-- The velocity support of the normalised kernel. -/
theorem kernel_range {n : ℕ} {L : ℝ} {y w : Vel} (h : kernel n L y w ≠ 0) :
    1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 := by
  obtain ⟨hl, hu⟩ := ζ_range (norm_nonneg w) (left_ne_zero_of_mul h)
  constructor <;> linarith

/-- Smoothness across the origin follows by pulling back the positive population. -/
theorem kernel_sample (n : ℕ) (L : ℝ) : Sample (kernel n L) := by
  refine ⟨?_, fun y w h => (kernel_range h).2⟩
  let g := fun p : Phase => (p.1 + (L / speed n) • (speed n • p.2), speed n • p.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he : Function.uncurry (kernel n L) =
      fun p : Phase => speed n ^ 3 * positivePart 0 n (g p) := by
    funext p
    have hK := speed_pos n
    unfold g
    rw [Function.uncurry, kernel_eq, neg_zero, sc_zero, one_mul,
      div_mul_cancel₀ _ hK.ne', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [he]
  exact contDiff_const.mul ((positivePart_smooth 0 n).comp hg)

/-- The velocity-odd part, without the factor one half. -/
def difference (n : ℕ) (L : ℝ) (y w : Vel) : ℝ :=
  kernel n L y w - kernel n L y (-w)

/-- Only the axial factors differ after reversing the direction. -/
theorem difference_eq (n : ℕ) (L : ℝ) (y w : Vel) :
    difference n L y w =
      ζ ‖w‖ * (factor (radius n) (transverse w y) *
        (line n (L * ‖w‖ + GaussianPulse.axial w y) -
          line n (L * ‖w‖ - GaussianPulse.axial w y))) := by
  rw [difference, kernel, kernel, norm_neg, transverse_reverse, axial_reverse,
    sub_eq_add_neg (L * ‖w‖), mul_sub, mul_sub]

/-- The difference is supported in the same annulus. -/
theorem difference_range {n : ℕ} {L : ℝ} {y w : Vel} (h : difference n L y w ≠ 0) :
    1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 := by
  rw [difference_eq] at h
  obtain ⟨hl, hu⟩ := ζ_range (norm_nonneg w) (left_ne_zero_of_mul h)
  constructor <;> linarith

/-- The smoothness and support hypotheses for differentiation of the integral. -/
theorem difference_sample (n : ℕ) (L : ℝ) : Sample (difference n L) := by
  refine ⟨?_, fun y w h => (difference_range h).2⟩
  let f := Function.uncurry (kernel n L)
  let g := fun p : Phase => (p.1,-p.2)
  have he : Function.uncurry (difference n L) = f - (f ∘ g) := rfl
  rw [he]
  have hd : ContDiff ℝ ∞ f := (kernel_sample n L).smooth
  apply ContDiff.sub hd
  apply hd.comp
  unfold g
  fun_prop

/-- Exact odd part formula at fixed normalised speed. -/
theorem paired_average (n : ℕ) (L : ℝ) :
    average (weighted (kernel n L)) =
      ((1:ℝ)/2) • average (weighted (difference n L)) := by
  funext y
  let f := weighted (kernel n L) y
  have he (w : Vel) : weighted (difference n L) y w = f w + f (-w) := by
    simp only [weighted, difference, sub_smul, f, smul_neg]
    rw [sub_eq_add_neg]
  have h : Integrable f := (kernel_sample n L).weighted_sample.integrable y
  change (∫ w, f w) = ((1:ℝ)/2) • (∫ w, weighted (difference n L) y w)
  simp_rw [he]
  rw [integral_add h h.comp_neg, integral_neg_eq_self, ← two_smul ℝ, smul_smul]
  norm_num

/-- The original current in packet variables as a paired integral. -/
theorem flux_eq (d : ℝ) (n : ℕ) (s : ℝ) :
    flux (positivePart d n) s = (sc n (speedPower - d) / 2) •
      average (weighted (difference n (s * speed n))) := by
  let L := s * speed n
  have hK := speed_pos n
  have ht (y w : Vel) :
      positivePart d n (y + s • (speed n • w), speed n • w) • (speed n • w) =
        (sc n (-d) * (speed n ^ 3)⁻¹ * speed n) • weighted (kernel n L) y w := by
    rw [kernel_eq, weighted, smul_smul, smul_smul, mul_right_comm _ _ (speed n)]
  have he : flux (positivePart d n) s = sc n (speedPower - d) • average (weighted (kernel n L)) := by
    funext y
    rw [flux, integral_scale_back hK]
    simp_rw [ht]
    rw [integral_smul, smul_smul, Pi.smul_apply]
    have hc : speed n ^ 3 * (sc n (-d) * (speed n ^ 3)⁻¹ * speed n) =
        sc n (speedPower - d) := by
      rw [show sc n (speedPower - d) = speed n * sc n (-d) by
        rw [speed, sc_mul, sub_eq_add_neg]]
      field_simp
    rw [hc]
    rfl
  rw [he, paired_average, smul_smul, ← mul_div_assoc, mul_one]

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
