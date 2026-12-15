module

public import BoltzmannBlowup.Characteristics.Ellipsoid
public import BoltzmannBlowup.Collision.OriginBound
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Angular bounds for the actual outgoing velocities

Apply the ellipsoid argument to the product of the outgoing brackets.
All estimates here use the scattering measure of (1.1), including its
normalisation by 4π. They hold even when the sum or difference of the
incoming velocities is zero.

§2.2, `eq:angular` (2.4). Main declarations `outgoingQ_pos`, `outgoing_three` and
`outgoing_four`.
-/

@[expose] public section
noncomputable section

open Metric MeasureTheory

namespace BoltzmannBlowup

/-- Product V'U' in (2.4). -/
def outgoingQ (v w : Vel) (σ : sphere (0 : Vel) 1) : ℝ :=
  bracket (postV v w σ.val) * bracket (postW v w σ.val)

/-- A unit direction for the sum, with arbitrary choice when the sum is zero. -/
theorem angular_axis (v w : Vel) :
    ∃ e : sphere (0 : Vel) 1, ‖v + w‖ • e.val = v + w := by
  by_cases hz : v + w = 0
  · obtain ⟨x, hx⟩ := exists_norm_eq Vel (show (0 : ℝ) ≤ 1 by norm_num)
    exact ⟨⟨x, by simpa only [mem_sphere, dist_zero_right] using hx⟩, by simp [hz]⟩
  · refine ⟨⟨NormedSpace.normalize (v + w), ?_⟩, NormedSpace.norm_smul_normalize _⟩
    simpa only [mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hz

/-- The exact product formula, in the form needed by the ellipsoid estimates. -/
theorem outgoingQ_sq (v w : Vel) (e : sphere (0 : Vel) 1)
    (he : ‖v + w‖ • e.val = v + w) (σ : sphere (0 : Vel) 1) :
    outgoingQ v w σ ^ 2 =
      ((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 -
      (‖v + w‖ * ‖v - w‖ / 2) ^ 2 * (inner ℝ e.val σ.val) ^ 2 := by
  have hσ : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  obtain ⟨hx, hy⟩ := outgoing_brackets v w σ.val hσ
  have hdot : inner ℝ (v + w) σ.val = ‖v + w‖ * inner ℝ e.val σ.val := by
    rw [← real_inner_smul_left, he]
  rw [outgoingQ, mul_pow, hx, hy, hdot]
  ring

/-- The discriminant Δ of the actual outgoing quadratic form is positive. -/
theorem outgoing_discriminant (v w : Vel) :
    ((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 - (‖v + w‖ * ‖v - w‖ / 2) ^ 2 =
      bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2 := by
  rw [div_pow (‖v + w‖ * ‖v - w‖), mul_pow, norm_add_sq_real, norm_sub_sq_real,
    bracket_sq, bracket_sq]
  ring

/-- Measurability of the angular product for any incoming pair. -/
theorem outgoingQ_measurable (v w : Vel) : Measurable (outgoingQ v w) := by
  unfold outgoingQ postV postW bracket
  fun_prop

/-- Neither bracket in the angular denominator can vanish. -/
theorem outgoingQ_pos (v w : Vel) (σ : sphere (0 : Vel) 1) : 0 < outgoingQ v w σ := by
  unfold outgoingQ bracket
  positivity

private theorem scattering_normalise {f : sphere (0 : Vel) 1 → ℝ} {D : ℝ}
    (hi : Integrable f (volume : Measure Vel).toSphere)
    (h : (∫ σ, f σ ∂(volume : Measure Vel).toSphere) ≤ 6 * Real.pi / D) :
    Integrable f scattering ∧ (∫ σ, f σ ∂scattering) ≤ (3 / 2) / D := by
  unfold scattering
  have hπ : 0 < 4 * Real.pi := by positivity
  refine ⟨hi.smul_measure (ENNReal.inv_lt_top.mpr
    (ENNReal.ofReal_pos.mpr hπ)).ne, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hπ.le, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hπ.le)).trans (le_of_eq ?_)
  rw [← mul_div_assoc, show 6 * Real.pi = 4 * Real.pi * (3 / 2) by ring,
    inv_mul_cancel_left₀ hπ.ne']

/-- Cubic endpoint of the true angular integral in (2.4), before the log correction. -/
theorem outgoing_three (v w : Vel) :
    Integrable (fun σ => (1 / outgoingQ v w σ) ^ 3) scattering ∧
      (∫ σ, (1 / outgoingQ v w σ) ^ 3 ∂scattering) ≤
        (3 / 2) / (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 *
          Real.sqrt (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2)) := by
  obtain ⟨e, he⟩ := angular_axis v w
  have hs : 0 < (bracket v ^ 2 + bracket w ^ 2) / 2 := by
    unfold bracket
    positivity
  have hd : 0 < ((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 -
      (‖v + w‖ * ‖v - w‖ / 2) ^ 2 := by
    rw [outgoing_discriminant, bracket_sq]
    positivity
  obtain ⟨hi, h⟩ := ellipsoid_three e hs hd (outgoingQ_measurable v w) (outgoingQ_pos v w)
    (outgoingQ_sq v w e he)
  rw [outgoing_discriminant] at h
  exact scattering_normalise hi h

/-- Quartic endpoint of the true angular integral in (2.4), before the log correction. -/
theorem outgoing_four (v w : Vel) :
    Integrable (fun σ => (1 / outgoingQ v w σ) ^ 4) scattering ∧
      (∫ σ, (1 / outgoingQ v w σ) ^ 4 ∂scattering) ≤
        (3 / 2) / (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 *
          (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2)) := by
  obtain ⟨e, he⟩ := angular_axis v w
  have hs : 0 < (bracket v ^ 2 + bracket w ^ 2) / 2 := by
    unfold bracket
    positivity
  have hd : 0 < ((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 -
      (‖v + w‖ * ‖v - w‖ / 2) ^ 2 := by
    rw [outgoing_discriminant, bracket_sq]
    positivity
  obtain ⟨hi, h⟩ := ellipsoid_four e hs hd (outgoingQ_measurable v w) (outgoingQ_pos v w)
    (outgoingQ_sq v w e he)
  rw [outgoing_discriminant] at h
  exact scattering_normalise hi h

end BoltzmannBlowup
