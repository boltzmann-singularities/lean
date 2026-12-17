module

public import BoltzmannSoft.Angular.LogRadial
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Tactic.FieldSimp

/-!
# Integrable errors for the velocity replacements

In §2.5 before the proof of `eq:profile` (2.10), extracting a positive
power of speed restores integrability. The bound `relative_speed_error`
uses the two extreme powers −3 and 0 to estimate the error for
−3 < γ < 0. The function `powerTail` regularises r^(−3−α) near zero
so that one whole-space integral bounds all the exterior errors.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set

namespace BoltzmannSoft.ProfileError

/-- An integrable upper bound for the exterior power r^(−3−α). -/
def powerTail (α : ℝ) (w : Vel) : ℝ :=
  (2 : ℝ) ^ (3 + α) * (1 + ‖w‖) ^ (-(3 + α))

/-- Any positive power improvement suffices in dimension three. -/
theorem powerTail_integrable {α : ℝ} (hα : 0 < α) : Integrable (powerTail α) := by
  have hdim : (Module.finrank ℝ Vel : ℝ) < 3 + α := by
    rw [show Module.finrank ℝ Vel = 3 by simp [Vel]]
    push_cast
    linarith only [hα]
  exact (integrable_one_add_norm (μ := volume) hdim).const_mul _

/-- The whole-space dominating function is nonnegative. -/
theorem powerTail_nonneg (α : ℝ) (w : Vel) : 0 ≤ powerTail α w := by
  unfold powerTail
  positivity

/-- The speed times B(U) becomes integrable after multiplication by r^(−α). -/
theorem speed_profile_extra (k : Kernel) {α : ℝ} (hα : 0 < α) {w : Vel} (hw : 1 ≤ ‖w‖) :
    speed k w * profile k w * ‖w‖ ^ (-α) ≤ powerTail α w := by
  have hr := zero_lt_one.trans_le hw
  refine (mul_le_mul_of_nonneg_right (AngularLog.profile_exterior k hr)
    (Real.rpow_nonneg hr.le (-α))).trans ?_
  have he : 1 / ‖w‖ ^ 3 * ‖w‖ ^ (-α) = ‖w‖ ^ (-(3 + α)) := by
    rw [neg_add, Real.rpow_add hr, Real.rpow_neg hr.le 3, Real.rpow_ofNat, one_div]
  rw [he, powerTail, ← neg_neg (3 + α), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    neg_neg, mul_comm, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity) (by norm_num)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hw]) (by linarith only [hα])

/-- Uniform control of the speed ratio in the exterior region. -/
theorem relative_speed_ratio {v w : Vel} (hv : ‖v‖ ≤ 1) (hw : 2 ≤ ‖w‖) :
    1 / 2 ≤ ‖v - w‖ / ‖w‖ ∧ ‖v - w‖ / ‖w‖ ≤ 2 ∧
      |‖v - w‖ / ‖w‖ - 1| ≤ 1 / ‖w‖ := by
  have hr : 0 < ‖w‖ := by linarith only [hw]
  have hl := norm_sub_le v (v - w)
  rw [sub_sub_cancel] at hl
  have hu := norm_sub_le v w
  refine ⟨(le_div_iff₀ hr).mpr (by linarith only [hl, hv, hw]),
    (div_le_iff₀ hr).mpr (by linarith only [hu, hv, hw]), ?_⟩
  rw [div_sub_one hr.ne', abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [hl, hv], by linarith only [hu, hv]⟩) hr.le

/-- At bounded observer velocity the soft speed costs at most an
absolute factor eight times the radial speed on r ≥ 2. -/
theorem relative_speed_le (k : Kernel) {v w : Vel} (hv : ‖v‖ ≤ 1) (hw : 2 ≤ ‖w‖) :
    speed k (v - w) ≤ 8 * speed k w := by
  have hr : 0 < ‖w‖ := by linarith only [hw]
  rw [speed, speed, ← div_le_iff₀ (Real.rpow_pos_of_pos hr k.γ),
    ← Real.div_rpow (norm_nonneg _) hr.le]
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1/2)
    (relative_speed_ratio hv hw).1 k.nonpos).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num) k.gt_neg_three.le).trans ?_
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1/2), Real.rpow_ofNat]
  norm_num

private theorem ratio_power_error (k : Kernel) {a : ℝ} (hl : 1 / 2 ≤ a) (hu : a ≤ 2) :
    |a ^ k.γ - 1| ≤ 56 * |a - 1| := by
  have ha : 0 < a := by linarith only [hl]
  have h : |a ^ k.γ - 1| ≤ |a ^ (-3 : ℝ) - 1| := by
    rcases le_total a 1 with h | h
    · have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha h k.nonpos
      have h₂ := Real.rpow_le_rpow_of_exponent_ge ha h k.gt_neg_three.le
      rw [abs_of_nonneg (sub_nonneg.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
      linarith only [h₂]
    · have h₁ := Real.rpow_le_one_of_one_le_of_nonpos h k.nonpos
      have h₂ := Real.rpow_le_rpow_of_exponent_le h k.gt_neg_three.le
      rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
      linarith only [h₂]
  refine h.trans ?_
  have he : a ^ (-3 : ℝ) - 1 = (1 - a) * (1 + a + a ^ 2) / a ^ 3 := by
    rw [Real.rpow_neg ha.le, Real.rpow_ofNat]
    field_simp
    ring
  have h₁ : 1 + a + a ^ 2 ≤ 7 := by linarith only [hu, pow_le_pow_left₀ ha.le hu 2]
  have h₂ : 1 / 8 ≤ a ^ 3 := by linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hl 3]
  rw [he, abs_div, abs_mul, abs_sub_comm (1 : ℝ), abs_of_nonneg (by positivity : 0 ≤ 1 + a + a ^ 2),
    abs_of_pos (pow_pos ha 3), div_le_iff₀ (pow_pos ha 3), mul_comm (56 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) (abs_nonneg _)

/-- The difference of the two powers is O(r^(γ−1)), uniformly for ‖v‖ ≤ 1. -/
theorem relative_speed_error (k : Kernel) {v w : Vel} (hv : ‖v‖ ≤ 1) (hw : 2 ≤ ‖w‖) :
    |speed k (v - w) - speed k w| ≤ 56 * (1 / ‖w‖) * speed k w := by
  obtain ⟨hl, hu, h⟩ := relative_speed_ratio hv hw
  have hr : 0 < ‖w‖ := by linarith only [hw]
  have he : speed k (v - w) - speed k w =
      ((‖v - w‖ / ‖w‖) ^ k.γ - 1) * speed k w := by
    rw [Real.div_rpow (norm_nonneg _) hr.le, speed, speed, sub_mul,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne', one_mul]
  rw [he, abs_mul, abs_of_nonneg (speed_nonneg k w)]
  exact mul_le_mul_of_nonneg_right
    ((ratio_power_error k hl hu).trans (mul_le_mul_of_nonneg_left h (by norm_num)))
    (speed_nonneg k w)

end BoltzmannSoft.ProfileError
