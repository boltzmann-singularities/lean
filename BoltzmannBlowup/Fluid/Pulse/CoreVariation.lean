module

public import BoltzmannBlowup.Fluid.Pulse.Core

/-!
# Pure and joint variations of the signed packet

For `eq:data` and `sec:perturbation` we use two restrictions of the
same variation map. In the first we allow translations in packet
positions and velocities. In the second we vary the linear coordinates
jointly, retaining the small velocity translation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {n : ℕ} {S : Packets}

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contract the translation in velocity to the size of the spatial scale. -/
def smallSecond (n : ℕ) : (E × Vel) →L[ℝ] (E × Vel) :=
  (ContinuousLinearMap.fst ℝ E Vel).prod
    (sc n (-1) • ContinuousLinearMap.snd ℝ E Vel)

/-- The two coordinates after this contraction. -/
theorem smallSecond_apply (n : ℕ) (q : E × Vel) :
    smallSecond E n q = (q.1, sc n (-1) • q.2) := rfl

/-- Uniform norm of the contraction. -/
theorem smallSecond_le (n : ℕ) : ‖smallSecond E n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  rw [one_mul, smallSecond_apply, Prod.norm_def]
  refine max_le (norm_fst_le q) ?_
  change ‖sc n (-1) • q.2‖ ≤ ‖q‖
  rw [norm_smul_of_nonneg (sc_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sc_le_one n (by norm_num))).trans (norm_snd_le q)

end

/-- Translation parameters embedded in the common variation space. -/
def translations : Phase →L[ℝ] Variation :=
  ContinuousLinearMap.inr ℝ (Vel →L[ℝ] Vel) Phase

/-- Simultaneous changes of linear coordinates and velocity shifts. -/
def joint : Param →L[ℝ] Variation :=
  (ContinuousLinearMap.fst ℝ (Vel →L[ℝ] Vel) Vel).prod
    ((ContinuousLinearMap.inr ℝ Vel Vel).comp (ContinuousLinearMap.snd ℝ (Vel →L[ℝ] Vel) Vel))

/-- Norm bound for the translation embedding. -/
theorem translations_le : ‖translations‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  change ‖((0:Vel →L[ℝ] Vel), q)‖ ≤ _
  simp only [Prod.norm_def, norm_zero, one_mul]
  exact max_eq_right (by positivity : 0 ≤ max ‖q.1‖ ‖q.2‖) |>.le

/-- Norm bound for the joint embedding. -/
theorem joint_le : ‖joint‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  change ‖(q.1, (0:Vel), q.2)‖ ≤ _
  simp only [Prod.norm_def, norm_zero, one_mul, max_eq_right (norm_nonneg _), le_refl]

/-- Explicit form of the translation variation in packet coordinates. -/
theorem shift_translations (n : ℕ) (p q : Phase) :
    shift n p (translations q) = p + smallSecond Vel n q := by
  change shift n p ((0:Vel →L[ℝ] Vel), q) = _
  simp only [shift, zero_apply, add_zero, smallSecond_apply]
  rfl

/-- Explicit form of the joint variation. -/
theorem shift_joint (n : ℕ) (p : Phase) (q : Param) :
    shift n p (joint q) = (p.1 + q.1 p.1, p.2 + q.1 p.2 + sc n (-1) • q.2) := by
  change shift n p (q.1, (0:Vel), q.2) = _
  simp only [shift, add_zero]

private theorem jet_signed_cost (n : ℕ) (p : Phase) {C : ℝ} (hc : 0 ≤ C) :
    sc n (3*κ) * (C * sc n γ * sc n (-4*κ) * jetWeight n p.1 p.2) ≤ C * sc n (γ-κ) := by
  rw [← mul_assoc, ← mul_assoc, mul_left_comm _ C, mul_assoc C, sc_mul, sc_mul,
    show 3*κ+γ+ -4*κ = γ-κ by ring]
  exact mul_le_of_le_one_right (mul_nonneg hc (sc_nonneg _ _)) (jetWeight_le_one _ _ _)

/-- Signed translation derivatives at order j have the small amplitude. -/
theorem Ready.translation_bound (hn : Ready S n) {j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : price (S.P n) j ≤ C * sc n γ) (p : Phase) :
    ‖iteratedFDeriv ℝ j (fun q => signed S n (shift n p (translations q))) 0‖ ≤
      C * sc n (γ-κ) := by
  simp only [shift_translations]
  refine (jet_affine hn.signed_smooth (smallSecond Vel n) p j).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (smallSecond_le _ _))).trans ?_
  exact (hn.signed_jet hc p).trans (mul_le_of_le_one_right
    (mul_nonneg hC (sc_nonneg _ _)) (jetWeight_le_one _ _ _))

/-- Signed derivatives under simultaneous changes obey the same small bound. -/
theorem Ready.joint_bound (hn : Ready S n) {j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : price (S.P n) j ≤ C * sc n γ) (p : Phase) :
    ‖iteratedFDeriv ℝ j (fun q => signed S n (shift n p (joint q))) 0‖ ≤
      C * sc n (γ-κ) := by
  let f (q : Param) := (S.P n).A (sc n κ) (p.1 + q.1 p.1, p.2 + q.1 p.2 + q.2)
  have hf : ContDiff ℝ ∞ f := ((S.P n).A_smooth _ hn.speed).comp
    (show ContDiff ℝ ∞ (fun q : Param => (p.1 + q.1 p.1, p.2 + q.1 p.2 + q.2)) by fun_prop)
  let L := smallSecond (Vel →L[ℝ] Vel) n
  have he : (fun q => signed S n (shift n p (joint q))) =
      fun q => sc n (3*κ) * f (L q) := by
    funext q
    rw [shift_joint]
    rfl
  have hl : ContDiff ℝ ∞ (fun q => f (L q)) := hf.comp L.contDiff
  rw [he, jet_mul_const hl (sc_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_left ?_ (sc_nonneg _ _)).trans (jet_signed_cost n p hC)
  exact (jet_restrict hf L (smallSecond_le _ _) j).trans (joint_price hn.speed hc p.1 p.2)

end BoltzmannBlowup.Fluid.Pulse
