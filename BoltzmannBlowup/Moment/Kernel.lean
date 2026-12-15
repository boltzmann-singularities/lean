module

public import BoltzmannBlowup.Moment.Defs
public import BoltzmannBlowup.Moment.Exchange
public import BoltzmannBlowup.Characteristics.LossTail
public import BoltzmannBlowup.Mild.SmallData

/-!
# The integrated kernel of the supremum moment estimate

Section 2.9, `eq:moment`. The kernel after Gaussian integration has
one translated loss tail and one reciprocal chord. We apply the
weighted exchange of relative directions, then the estimate `eq:tail`
with cutoff one. The main bound `lintegral_momentKernel` applies to
any nonnegative measurable velocity profile, even with infinite moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- Product of the moment density with the translated tail from `eq:tail`. -/
def momentDensity (k : Kernel) (F : Vel → ℝ≥0∞) (p : Vel × Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (bracket p.1 ^ k.γ) * F p.1 *
    ENNReal.ofReal (‖p.1 - p.2‖ ^ (k.γ - 1) * profile k p.2)

/-- The unrestricted majorant of §2.9, with the angular factor written as
the reciprocal chord between the two relative directions. -/
def momentKernel (k : Kernel) (F : Vel → ℝ≥0∞) (v : Vel) (z : CollisionSpace) : ℝ≥0∞ :=
  momentDensity k F (postV v z.1 z.2.val, postW v z.1 z.2.val) *
    invChord (v - z.1) z.2.val

variable {F : Vel → ℝ≥0∞}

private theorem momentDensity_measurable (k : Kernel) (hF : Measurable F) :
    Measurable (momentDensity k F) := by
  unfold momentDensity profile bracket
  fun_prop

/-- Borel measurability before averaging the collision majorant. -/
theorem momentKernel_measurable (k : Kernel) (hF : Measurable F) :
    Measurable (Function.uncurry (momentKernel k F)) := by
  unfold Function.uncurry momentKernel
  exact ((momentDensity_measurable k hF).comp
    (by unfold postV postW; fun_prop)).mul (by unfold invChord; fun_prop)

/-- Borel measurability after averaging in the partner and direction. -/
theorem momentKernel_average_measurable (k : Kernel) (hF : Measurable F) :
    Measurable (fun v => ∫⁻ z, momentKernel k F v z ∂collisionMeasure) :=
  (momentKernel_measurable k hF).lintegral_prod_right

private theorem lintegral_momentDensity (k : Kernel) (F : Vel → ℝ≥0∞) :
    (∫⁻ v : Vel, ∫⁻ w : Vel, momentDensity k F (v,w)) ≤ 64 * supMoment k F := by
  rw [supMoment, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun v => ?_
  have he : {w : Vel | 1 ≤ bracket w} = univ := by
    refine eq_univ_of_forall fun w => ?_
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖w‖))
  have ht := loss_tail k v zero_lt_one
  rw [he, Measure.restrict_univ, div_one, integrableOn_univ] at ht
  have hn (w : Vel) : 0 ≤ ‖v - w‖ ^ (k.γ - 1) * profile k w :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (profile_pos k w).le
  have hm : Measurable (fun w : Vel =>
      ENNReal.ofReal (‖v - w‖ ^ (k.γ - 1) * profile k w)) := by
    unfold profile bracket
    fun_prop
  simp only [momentDensity]
  rw [lintegral_const_mul _ hm,
    ← ofReal_integral_eq_lintegral_ofReal ht.1 (ae_of_all _ hn), mul_comm (64 : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_ofNat 64]
  exact ENNReal.ofReal_le_ofReal (ht.2.trans (by linarith only [Real.pi_le_four]))

/-- The integrated velocity majorant in the recurrence of §2.9 is
controlled by the previous supremum moment, uniformly for 0 ≤ γ ≤ 1. -/
theorem lintegral_momentKernel (k : Kernel) (hF : Measurable F) :
    (∫⁻ v : Vel, ∫⁻ z, momentKernel k F v z ∂collisionMeasure) ≤
      192 * supMoment k F := by
  refine (lintegral_collision_invChord (momentDensity_measurable k hF)).trans ?_
  refine (mul_le_mul_right (lintegral_momentDensity k F) _).trans_eq ?_
  rw [← mul_assoc]
  norm_num

end BoltzmannBlowup
