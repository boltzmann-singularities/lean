module

public import BoltzmannBlowup.Fluid.GaussianPulse.Floor.Error
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# A lower bound on the gain from velocity $L^1$ closeness

The zero-velocity equation in `sec:conclude` has a gain bounded away from zero
if the velocity distribution is sufficiently close to the Maxwellian. The
bound holds on the full nonnegative $L^1$ neighbourhood where the collision
integral is defined.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.GaussianPulse.Floor

open Gain

variable {f : Vel → ℝ} {m η : ℝ}

private theorem maxwell_min :
    ∃ m > (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 → m ≤ M v := by
  have h : (Metric.closedBall (0:Vel) 1).Nonempty :=
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨u,_,hu⟩ := (isCompact_closedBall ..).exists_isMinOn h continuous_M.continuousOn
  exact ⟨M u,M_pos u,fun v hv => hu (show v ∈ Metric.closedBall (0:Vel) 1 by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv)⟩

private theorem product_lower {x y e d : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hd : 0 ≤ d) (h₁ : m ≤ x + e) (h₂ : m ≤ y + d) :
    m^2 ≤ x * y + m * (e + d) := by
  by_cases h : e ≤ m
  · have h' : (m-e)*(m-d) ≤ x*y :=
      (mul_le_mul_of_nonneg_left (by linarith only [h₂] : m-d ≤ y)
        (sub_nonneg.mpr h)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [h₁]) hy)
    linarith only [h',mul_nonneg he hd]
  · rw [sq]
    exact (mul_le_mul_of_nonneg_left
      ((le_of_not_ge h).trans (le_add_of_nonneg_right hd)) hm.le).trans
        (le_add_of_nonneg_left (mul_nonneg hx hy))

private theorem pointwise (hm : 0 < m) (hb : ∀ v : Vel, ‖v‖ ≤ 1 → m ≤ M v)
    (hn : ∀ v, 0 ≤ f v) (p : CollisionSpace) :
    m^2 * region.indicator (1 : CollisionSpace → ℝ) p ≤
      QplusTerm f f 0 p + m * error (fun v => |f v - M v|) p := by
  unfold QplusTerm error
  by_cases hp : p ∈ region
  · obtain ⟨h₁,h₂,_,_⟩ := region_bounds hp
    have h (v : Vel) (hv : ‖v‖ ≤ 1) : m ≤ f v + |f v - M v| := by
      linarith only [hb v hv,neg_le_abs (f v - M v)]
    rw [indicator_of_mem hp,Pi.one_apply,mul_one,indicator_of_mem hp]
    exact product_lower hm (hn _) (hn _) (abs_nonneg _) (abs_nonneg _) (h _ h₁) (h _ h₂)
  · rw [indicator_of_notMem hp,mul_zero,indicator_of_notMem hp,mul_zero,add_zero]
    exact mul_nonneg (hn _) (hn _)

/-- The gain loses at most $4m$ times the distance in velocity $L^1$
from its lower bound on the selected collision volume. -/
theorem gain_comparison (hm : 0 < m) (hb : ∀ v : Vel, ‖v‖ ≤ 1 → m ≤ M v)
    (hn : ∀ v, 0 ≤ f v) (hf : Measurable f) (hi : Integrable f)
    (hq : Integrable (QplusTerm f f 0) collisionMeasure)
    (hη : (∫ v, |f v - M v|) ≤ η) :
    m^2 * collisionMeasure.real region ≤ Qplus f f 0 + 4*m*η := by
  let g := fun v => |f v - M v|
  have hg : Measurable g := by
    have := continuous_M.measurable
    unfold g
    fun_prop
  have he := error_bound hg
    (IntegralBound.of_nonneg (fun _ => abs_nonneg _) (hi.sub integrable_M).abs hη)
  have hi' := he.integrable (error_measurable hg)
  have hr : Integrable (region.indicator (1 : CollisionSpace → ℝ)) collisionMeasure :=
    (integrableOn_const region_finite (C := (1:ℝ))).integrable_indicator region_measurable
  have h := integral_mono (hr.const_mul (m^2)) (hq.add (hi'.const_mul m))
    (pointwise hm hb hn)
  rw [integral_const_mul,integral_indicator_one region_measurable,
    integral_add' hq (hi'.const_mul m),integral_const_mul] at h
  unfold Qplus
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he.abs_le) hm.le).trans_eq (by ring)

/-- A sufficiently small distance to the Maxwellian gives both a
positive lower bound on the gain and an upper bound on the mass. -/
theorem near_equilibrium :
    ∃ a > (0:ℝ), ∃ η > (0:ℝ), ∀ {f : Vel → ℝ}, (∀ v, 0 ≤ f v) →
      Measurable f → Integrable f → Integrable (QplusTerm f f 0) collisionMeasure →
      (∫ v, |f v - M v|) ≤ η → a ≤ Qplus f f 0 ∧ mass f ≤ 2 := by
  obtain ⟨m,hm,hb⟩ := maxwell_min
  have hp := region_pos
  refine ⟨m^2 * collisionMeasure.real region / 2,by positivity,
    min (m * collisionMeasure.real region / 8) 1,by positivity,?_⟩
  intro f hn hf hi hq hη
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη
  constructor
  · linarith only [gain_comparison hm hb hn hf hi hq h₁]
  · have h := integral_mono (hi.sub integrable_M) (hi.sub integrable_M).abs
      (fun _ => le_abs_self _)
    rw [integral_sub' hi integrable_M,integral_M] at h
    unfold mass
    linarith only [h.trans h₂]

end BoltzmannBlowup.Fluid.GaussianPulse.Floor
