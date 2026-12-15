module

public import BoltzmannBlowup.Fluid.GaussianPulse.Floor.Region

/-!
# Comparing the outgoing distributions in collision volume

On the collision set used for `eq:diff`, the larger of two relevant
speeds is at most twice the smaller. For each outgoing variable we
obtain a uniform $L^1$ estimate by integrating the radial kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.GaussianPulse.Floor

open Gain

private def cutoff (u : ℝ) : ℝ → ℝ≥0∞ := (Iic (2*u)).indicator (fun _ => 1)

private theorem cutoff_measurable : Measurable (Function.uncurry cutoff) := by
  unfold Function.uncurry cutoff
  simp only [Set.indicator,mem_Iic]
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    measurable_const measurable_const

private theorem cutoff_mass {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (2 / u) * (∫⁻ r in Ici u, cutoff u r) ≤ ENNReal.ofReal 2 := by
  rw [cutoff,setLIntegral_indicator measurableSet_Iic,Iic_inter_Ici,setLIntegral_one,
    Real.volume_Icc,show 2*u-u = u by ring,← ENNReal.ofReal_mul (by positivity)]
  rcases hu.eq_or_lt with rfl|hu
  · simp
  · rw [div_mul_cancel₀ _ hu.ne']

private def far (g : Vel → ℝ) (p : CollisionSpace) : ℝ :=
  if ‖p.1‖ ≤ 2 * ‖postW 0 p.1 p.2‖ then g (postW 0 p.1 p.2) else 0

private theorem far_bound {g : Vel → ℝ} {B : ℝ} (hg : Measurable g)
    (hi : IntegralBound volume g B) :
    IntegralBound collisionMeasure (far g) (2*B) := by
  let f := fun u => ENNReal.ofReal |g u|
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨mul_nonneg zero_le_two hi.nonneg,?_⟩
  calc
    _ = ∫⁻ p, f (postW 0 p.1 p.2) *
        cutoff ‖postW 0 p.1 p.2 - 0‖ ‖0 - p.1‖ ∂collisionMeasure := by
      refine lintegral_congr fun p => ?_
      simp only [f,far,cutoff,sub_zero,zero_sub,norm_neg,indicator,mem_Iic]
      split <;> simp
    _ ≤ ∫⁻ u, f u * ENNReal.ofReal 2 := by
      rw [lintegral_postW_radial 0 hf cutoff_measurable]
      exact lintegral_mono (fun u => mul_le_mul_right (cutoff_mass (norm_nonneg _)) _)
    _ ≤ _ := by
      rw [lintegral_mul_const _ hf,mul_comm,ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_right hi.le _

private def reverse (p : CollisionSpace) : CollisionSpace := (p.1,-p.2)

private theorem reverse_preserving : MeasurePreserving reverse collisionMeasure collisionMeasure :=
  (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg

/-- Errors from either outgoing factor, integrated on the selected event. -/
def error (g : Vel → ℝ) (p : CollisionSpace) : ℝ :=
  region.indicator (fun q => g (postV 0 q.1 q.2) + g (postW 0 q.1 q.2)) p

/-- The error is a measurable function of the collision parameters. -/
theorem error_measurable {g : Vel → ℝ} (hg : Measurable g) : Measurable (error g) := by
  unfold error
  exact ((hg.comp (by unfold postV;fun_prop)).add
    (hg.comp (by unfold postW;fun_prop))).indicator region_measurable

/-- The sum of the two errors costs at most four times the velocity norm. -/
theorem error_bound {g : Vel → ℝ} {B : ℝ} (hg : Measurable g)
    (hi : IntegralBound volume g B) :
    IntegralBound collisionMeasure (error g) (4*B) := by
  have hm : Measurable (far g) := by
    unfold far postW
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (hg.comp (by fun_prop)) measurable_const
  have h := far_bound hg hi
  rw [show 4*B = 2*B + 2*B by ring]
  refine h.add_of_le (h.comp reverse_preserving hm) hm fun p => ?_
  by_cases hp : p ∈ region
  · obtain ⟨_,_,hv,hw⟩ := region_bounds hp
    have hr : postW 0 (reverse p).1 (reverse p).2 = postV 0 p.1 p.2 := by
      simp only [postW,postV,reverse,coe_neg_sphere,smul_neg,sub_neg_eq_add]
    rw [error,indicator_of_mem hp,far,ite_eq_left hw,far,hr,ite_eq_left (show
      ‖(reverse p).1‖ ≤ 2 * ‖postV 0 p.1 p.2‖ from hv),add_comm (g _)]
    exact abs_add_le _ _
  · rw [error,indicator_of_notMem hp,abs_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end BoltzmannBlowup.Fluid.GaussianPulse.Floor
