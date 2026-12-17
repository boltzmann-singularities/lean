module

public import BoltzmannSoft.Regularity.Weights
public import BoltzmannSoft.Collision.Operator
public import Mathlib.Tactic.GCongr

/-!
# Geometry of the two terms in the collision operator

For `eq:product` (2.8) in §2.4, take the difference of incoming velocities
as integration variable. Both terms use the same `Split` estimates.
The key bounds are `relative_bound`, `Split.focus` and `Split.radii`.
Common phase translations commute with the displacements.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

/-- The displacements of the two inputs relative to the output velocity.
The two algebraic conditions hold both before and after a collision. -/
structure Split where
  /-- Displacement in the first input. -/
  left : CollisionSpace → Vel
  /-- Displacement in the second input. -/
  right : CollisionSpace → Vel
  /-- The first displacement is continuous in the integration variables. -/
  left_cont : Continuous left
  /-- The second displacement is continuous in the integration variables. -/
  right_cont : Continuous right
  /-- The sum of squares is preserved under every common translation and dilation. -/
  energy : ∀ (x : Vel) (c : ℝ) (p : CollisionSpace),
    ‖x + c • left p‖ ^ 2 + ‖x + c • right p‖ ^ 2 = ‖x‖ ^ 2 + ‖x + c • p.1‖ ^ 2

/-- The two inputs of the gain. -/
def outgoing : Split where
  left := fun p => postV 0 p.1 p.2
  right := fun p => postW 0 p.1 p.2
  left_cont := by unfold postV; fun_prop
  right_cont := by unfold postW; fun_prop
  energy := by
    intro x c p
    have hs : ‖p.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
    simpa only [smul_zero, add_zero] using shifted_energy x 0 p.1 p.2 c hs

/-- The two inputs of the loss. -/
def incoming : Split where
  left := fun _ => 0
  right := Prod.fst
  left_cont := continuous_const
  right_cont := continuous_fst
  energy := by simp

/-- Initial phase point whose position at time `t` agrees with the output
and whose velocity is displaced by `b`. -/
def shift (t : ℝ) (z : Phase) (b : Vel) : Phase := z + (-t • b, b)

/-- The displacement in phase space is independent of the base point. -/
theorem shift_add (t : ℝ) (z h : Phase) (b : Vel) :
    shift t (z + h) b = shift t z b + h := add_right_comm _ _ _

/-- Focusing coordinate of the shifted trajectory. -/
theorem Y_shift (t : ℝ) (z : Phase) (b : Vel) :
    Y (shift t z b) = Y z + (1 - t) • b := by
  simp only [Y, shift, Prod.fst_add, Prod.snd_add]
  module

/-- Size of the incoming partner's focusing coordinate. -/
def partner (t : ℝ) (z : Phase) (p : CollisionSpace) : ℝ :=
  ‖Y z + (1 - t) • p.1‖

/-- A constant controlling velocity changes on a slab ending at `T < 1`. -/
def factor (T : ℝ) : ℝ := 2 + (1 - T)⁻¹

/-- The geometric constant dominates one. -/
theorem factor_one {T : ℝ} (hT : T < 1) : 1 ≤ factor T := by
  unfold factor
  linarith [inv_pos.mpr (sub_pos.mpr hT)]

/-- The relative speed is controlled by the two focusing coordinates. -/
theorem relative_bound {T t : ℝ} (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    ‖p.1‖ ≤ (1 - T)⁻¹ * (‖Y z‖ + partner t z p) := by
  rw [le_inv_mul_iff₀ (sub_pos.mpr hT)]
  have hi : (1 - t) * ‖p.1‖ ≤ ‖Y z‖ + partner t z p := by
    have h := norm_sub_le (Y z + (1 - t) • p.1) (Y z)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht.trans hT.le))] at h
    exact h.trans_eq (add_comm ..)
  exact (mul_le_mul_of_nonneg_right (by linarith only [ht] : 1 - T ≤ 1 - t)
    (norm_nonneg p.1)).trans hi

/-- Nonnegativity of the partner radius. -/
theorem partner_nonneg (t : ℝ) (z : Phase) (p : CollisionSpace) : 0 ≤ partner t z p :=
  norm_nonneg _

/-- Either relative displacement has size at most the relative speed. -/
theorem Split.displacements (S : Split) (p : CollisionSpace) :
    ‖S.left p‖ ≤ ‖p.1‖ ∧ ‖S.right p‖ ≤ ‖p.1‖ := by
  have h := S.energy 0 1 p
  simp only [zero_add, one_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at h
  constructor <;> nlinarith only [h, sq_nonneg ‖S.left p‖, sq_nonneg ‖S.right p‖,
    norm_nonneg (S.left p), norm_nonneg (S.right p), norm_nonneg p.1]

/-- Shifted energy identity in characteristic coordinates. -/
theorem Split.focus (S : Split) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    ‖Y (shift t z (S.left p))‖ ^ 2 + ‖Y (shift t z (S.right p))‖ ^ 2 =
      ‖Y z‖ ^ 2 + partner t z p ^ 2 := by
  rw [Y_shift, Y_shift]
  exact S.energy _ _ _

private theorem radius_control {T t : ℝ} (hT : T < 1) (ht : t ≤ T)
    (z : Phase) (p : CollisionSpace) {b : Vel} (hb : ‖b‖ ≤ ‖p.1‖) :
    radius (shift t z b) ≤ factor T * (1 + partner t z p) * radius z := by
  have hn := partner_nonneg t z p
  have hy := norm_nonneg (Y z)
  have h₀ : 0 < (1 - T)⁻¹ := inv_pos.mpr (sub_pos.mpr hT)
  have hv := hb.trans (relative_bound hT ht z p)
  have hshift' : ‖Y (shift t z b)‖ ≤ 2 * ‖Y z‖ + partner t z p := by
    rw [Y_shift]
    have h := norm_add_le (Y z) ((1-t) • b)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht.trans hT.le))] at h
    have hp := norm_sub_le (Y z + (1-t) • p.1) (Y z)
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (ht.trans hT.le))] at hp
    unfold partner
    linarith only [h, hp, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (ht.trans hT.le))]
  have h₁ : radius (shift t z b) ≤ radius z + ((1 - T)⁻¹ + 1) * (‖Y z‖ + partner t z p) := by
    unfold radius
    change 1 + ‖z.2 + b‖ + ‖Y (shift t z b)‖ ≤ _
    linarith only [norm_add_le z.2 b, hshift', hv]
  have h₃ : ‖Y z‖ + partner t z p ≤ (1 + partner t z p) * radius z := by
    have hr : ‖Y z‖ ≤ radius z := by unfold radius; linarith [norm_nonneg z.2]
    linarith only [hr, mul_le_mul_of_nonneg_left (radius_one z) hn]
  unfold factor
  linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (1 - T)⁻¹ + 1),
    mul_nonneg hn (radius_pos z).le]

/-- Either input radius is controlled with one power of the partner radius. -/
theorem Split.radii (S : Split) {T t : ℝ} (hT : T < 1) (ht : t ≤ T)
    (z : Phase) (p : CollisionSpace) :
    radius (shift t z (S.left p)) ≤ factor T * (1 + partner t z p) * radius z ∧
    radius (shift t z (S.right p)) ≤ factor T * (1 + partner t z p) * radius z :=
  ⟨radius_control hT ht z p (S.displacements p).1,
    radius_control hT ht z p (S.displacements p).2⟩

/-- One power of the incoming focusing radius and one power of its partner
suffice for the relative speed. -/
theorem relative_factor {T t : ℝ} (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    1 + ‖p.1‖ ≤ factor T * (1 + ‖Y z‖) * (1 + partner t z p) := by
  have hp := partner_nonneg t z p
  have hn := norm_nonneg (Y z)
  have hi : 0 < (1 - T)⁻¹ := inv_pos.mpr (sub_pos.mpr hT)
  have hm : ‖Y z‖ + partner t z p ≤ (1 + ‖Y z‖) * (1 + partner t z p) := by
    linarith only [mul_nonneg hp hn]
  unfold factor
  linarith only [relative_bound hT ht z p, mul_le_mul_of_nonneg_left hm hi.le, hm, hp, hn, mul_nonneg hn hp]

end BoltzmannSoft.Regular
