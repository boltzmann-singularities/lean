module

public import BoltzmannBlowup.Fluid.Gain.Carleman
public import BoltzmannBlowup.Fluid.Gain.Geometry

/-!
# Pointwise gain estimate for the capped equation

In the approximation of `eq:BE` used for Remark 4, we need a gain estimate
linear both in the mass and in the weighted supremum. A squared angular
factor allows a change of variables to the other outgoing velocity, even
near the degenerate grazing set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Regular (norm_le_bracket)

/-- The squared angular factor assigned to the second outgoing velocity. -/
def angle (v u z : Vel) : ℝ := if u = z then 1 else ‖z - v‖ ^ 2 / ‖u - z‖ ^ 2

/-- Nonnegativity of each angular share. -/
theorem angle_nonneg (v u z : Vel) : 0 ≤ angle v u z := by
  unfold angle
  split <;> positivity

private theorem both_angles (v u z : Vel) : 1 ≤ 2 * (angle v u z + angle v z u) := by
  by_cases h : u = z
  · subst z
    norm_num [angle]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [angle, angle, ite_eq_right h, ite_eq_right (Ne.symm h), norm_sub_rev z u,
    ← add_div, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < ‖u-z‖ ^ 2)]
  have ht : ‖u - z‖ ≤ ‖u - v‖ + ‖z - v‖ := by
    simpa only [dist_eq_norm] using dist_triangle_right u z v
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖u - v‖ - ‖z - v‖)]

private theorem angular_weight {V A b r : ℝ} (hV : 0 < V) (hA : 0 < A)
    (hr : 0 < r) (hv : V ≤ 2*A) (hb : V ≤ 2*b) (hu : r ≤ 2*A) :
    A ^ (-(12:ℝ)) ≤ 16384 * V ^ (-(12:ℝ)) * (b^2 / r^2) := by
  rw [Real.rpow_neg hV.le, Real.rpow_neg hA.le, Real.rpow_ofNat, Real.rpow_ofNat]
  field_simp
  calc
    _ = V ^ 10 * V ^ 2 * r ^ 2 := by ring
    _ ≤ (2*A) ^ 10 * (2*b) ^ 2 * (2*A) ^ 2 := by gcongr
    _ = _ := by ring

private theorem angle_fast {v u z : Vel} (hvu : bracket v ≤ 2 * bracket u)
    (huz : ‖u - z‖ ≤ 2 * bracket u) (hz : 2 * bracket z ≤ bracket v) :
    bracket u ^ (-(12:ℝ)) ≤ 16384 * bracket v ^ (-(12:ℝ)) * angle v u z := by
  have hb : bracket v ≤ 2 * ‖z - v‖ := by linarith only [Gain.bracket_triangle v z, hz]
  by_cases h : u = z
  · rw [angle, ite_eq_left h, mul_one]
    have hw := Gain.decay_compare (bracket_pos v) (bracket_pos u) (by norm_num : (0:ℝ) < 2)
      (by norm_num : (0:ℝ) ≤ 12) hvu
    rw [Real.rpow_ofNat] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by norm_num) (by have := bracket_pos v; positivity))
  rw [angle, ite_eq_right h]
  exact angular_weight (bracket_pos v) (bracket_pos u) (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    hvu hb huz

private theorem two_large {s t A a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ 2*(a + b))
    (hs' : s ≤ 4096*A) (ht' : t ≤ 4096*A) :
    s*t ≤ 16384*A * (t*a + s*b) := by
  have hA : 0 ≤ A := by linarith only [hs, hs']
  calc
    _ ≤ s*t * (2*(a + b)) := le_mul_of_one_le_right (by positivity) hab
    _ = 2*(s*(t*a) + t*(s*b)) := by ring
    _ ≤ 2*((4096*A)*(t*a) + (4096*A)*(s*b)) := by gcongr
    _ = 8192*A*(t*a + s*b) := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem angle_ordered {f : Vel → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ q, 0 ≤ f q) (hf : ∀ q, f q ≤ B * bracket q ^ (-(12:ℝ)))
    {v u z : Vel} (he : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖z‖ ^ 2) (hz : ‖z‖ ≤ ‖u‖) :
    f u * f z ≤ 16384 * (B * bracket v ^ (-(12:ℝ))) *
      (f z * angle v u z + f u * angle v z u) := by
  have hv := bracket_pos v
  have hvu : bracket v ≤ 2 * bracket u := by
    apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (bracket_pos _).le)
    nlinarith only [he, pow_le_pow_left₀ (norm_nonneg _) hz 2,
      bracket_sq v, bracket_sq u, sq_nonneg ‖u‖]
  have large (q : Vel) (hq : bracket v ≤ 2 * bracket q) :
      f q ≤ 4096 * (B * bracket v ^ (-(12:ℝ))) := by
    have hw := Gain.decay_compare hv (bracket_pos q) (by norm_num : (0:ℝ) < 2)
      (by norm_num : (0:ℝ) ≤ 12) hq
    rw [Real.rpow_ofNat] at hw
    refine (hf q).trans ((mul_le_mul_of_nonneg_left hw hB).trans_eq ?_)
    ring
  rcases le_total (bracket v) (2 * bracket z) with h | h
  · exact two_large (hn u) (hn z) (angle_nonneg _ _ _) (angle_nonneg _ _ _)
      (both_angles v u z) (large u hvu) (large z h)
  have hr : ‖u - z‖ ≤ 2 * bracket u := by
    linarith only [norm_sub_le u z, hz, norm_le_bracket u]
  have hf' := (hf u).trans (mul_le_mul_of_nonneg_left (angle_fast hvu hr h) hB)
  calc
    _ ≤ B * (16384 * bracket v ^ (-(12:ℝ)) * angle v u z) * f z :=
      mul_le_mul_of_nonneg_right hf' (hn z)
    _ = 16384 * (B * bracket v ^ (-(12:ℝ))) * (f z * angle v u z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (hn _) (angle_nonneg _ _ _))) (by positivity)

/-- Angular majorant with only one velocity weight and two copies of a
single input. The remaining copy will be integrated against mass. -/
theorem angle_estimate {f : Vel → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ q, 0 ≤ f q) (hf : ∀ q, f q ≤ B * bracket q ^ (-(12:ℝ)))
    (v : Vel) (p : CollisionSpace) :
    let u := postV v p.1 p.2.val
    let z := postW v p.1 p.2.val
    f u * f z ≤ 16384 * (B * bracket v ^ (-(12:ℝ))) *
      (f z * angle v u z + f u * angle v z u) := by
  intro u z
  have hσ : ‖p.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
  have he : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [show ‖u‖ ^ 2 + ‖z‖ ^ 2 = _ from collision_energy v p.1 p.2.val hσ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rcases le_total ‖z‖ ‖u‖ with h | h
  · exact angle_ordered hB hn hf he h
  rw [add_comm] at he
  rw [mul_comm (f u), add_comm]
  exact angle_ordered hB hn hf he h

end BoltzmannBlowup.Fluid.Capped
