module

public import BoltzmannBlowup.Fluid.UniformPerturb.Localized

/-!
# Decay of the action gradient for fast particles

Section 6, `eq:error`. In addition to the attenuation estimate for
the coefficient, its spatial variation enjoys the full inverse
velocity weight. First prove a finite difference bound on the
closed slab, then pass to the derivative before the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

/-- Retain the actual narrow mass until after the time integral. -/
def majorant (ε T L t : ℝ) (x : Vel) :=
  mass (narrow ε T decayQ t x) + L * bracket x ^ (-transportB)

/-- The time-dependent majorant is measurable on each flight. -/
theorem majorant_measurable (ε T L t : ℝ) (x v : Vel) :
    Measurable (fun s => majorant ε T L s (freeX ε (s-t) x v)) := by
  refine ((narrow_line ε T t x v).stronglyMeasurable.integral_prod_right'.measurable).add ?_
  unfold freeX bracket
  fun_prop

/-- The narrow and broad density bounds both yield the same fast-flight
gain, with a slight improvement on the narrow part alone. -/
theorem majorant_flight (hε : 0 < ε) (hU : 0 ≤ U) (hL : 0 ≤ L) :
    ∃ J > (0:ℝ), ∀ T, ∀ t ∈ Icc 0 U, ∀ x v,
      IntegralBound (volume.restrict (Icc 0 t))
        (fun s => majorant ε T L s (freeX ε (s-t) x v))
        (J * bracket v ^ (-transportB)) := by
  obtain ⟨A,hA,ha⟩ := narrow_flight_q hε
  obtain ⟨B,hB,hb⟩ := spatial_flight_integral hε hU
  refine ⟨A+L*B,by positivity,fun T t ht x v => ?_⟩
  refine ((ha T t x v).add ((hb t ht x v).const_mul hL)
    (narrow_line ε T t x v).stronglyMeasurable.integral_prod_right'.measurable).enlarge ?_
  rw [add_mul,← mul_assoc L]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (bracket_one _) (by norm_num [decayQ])) hA.le) _

/-- The integral of the localized derivative profile is bounded by
the flight majorant. -/
theorem localized_mass (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) (hK : 0 ≤ K) :
    ∃ L ≥ (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x,
      IntegralBound volume (localWeight ε T K t x) (majorant ε T L t x) := by
  obtain ⟨_,_,ha⟩ := narrow_mass_time hε hT (le_refl decayQ) (by norm_num [decayQ])
  obtain ⟨B,hB,hb⟩ := tails_mass
  refine ⟨K*B,by positivity,fun t ht x => ?_⟩
  have hi := (ha t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x).integrable (measurable_narrow ..)
  have hu := IntegralBound.of_nonneg (fun _ => (narrow_pos ..).le) hi le_rfl
  rw [majorant,mul_assoc K]
  exact hu.add ((hb x).const_mul hK) (measurable_narrow ..)

/-- Position differences of the density with a coefficient integrable
along fast trajectories. -/
theorem density (h : Family ε T U B D G) :
    ∃ L ≥ (0:ℝ), ∃ C > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ regularTimes T U, ∀ x y : Vel, ‖y-x‖ ≤ 1 →
        |rho F t x - rho F t y| ≤ C * ‖y-x‖ *
          (majorant ε T L t x + majorant ε T L t y) := by
  obtain ⟨K,hK,C,hC,hc⟩ := increments h
  obtain ⟨L,hL,hl⟩ := localized_mass h.knudsen h.focus.le h.upper (zero_le_one.trans hK)
  obtain ⟨_,hk⟩ := kernel_bounds h.knudsen h.focus.le h.upper
  refine ⟨L,hL,C,hC,?_⟩
  intro a H F hm t ht x y hxy
  have hr := hc hm t ht.1 x y hxy
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have hw := hf.toSolution.weighted
  have hi (z) := (hk.number h.radius.le hw ht z).integrable (hw.joint.measurable ht.1 z)
  rw [rho,rho,mass,mass,← integral_sub (hi x) (hi y)]
  exact (((hl t ht x).add (hl t ht y) (measurable_localWeight ..)).dom
    (show 0 ≤ C*‖y-x‖ by positivity) hr).abs_le

/-- The action is Lipschitz in position, with a constant decaying at
the same rate in velocity as the action defect. The estimate holds
on the entire closed slab, without assuming classical differentiability. -/
theorem action_lipschitz (h : Family ε T U B D G) :
    ∃ C > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ Icc 0 U, ∀ x y : Vel, ‖y-x‖ ≤ 1 → ∀ v,
        |action ε F t y v - action ε F t x v| ≤
          C * bracket v ^ (-transportB) * ‖y-x‖ := by
  obtain ⟨L,hL,A,hA,ha⟩ := density h
  obtain ⟨J,hJ,hj⟩ := majorant_flight h.knudsen (h.focus.le.trans h.reach) hL
  obtain ⟨_,hk⟩ := kernel_bounds h.knudsen h.focus.le h.upper
  refine ⟨A*(J+J),by positivity,?_⟩
  intro a H F hm t ht x y hxy v
  have hr := ha hm
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have hb := ((hj T t ht x v).add (hj T t ht y v) (majorant_measurable ..)).const_mul hA.le
  rw [mul_assoc A,add_mul J]
  refine action_increment h.knudsen h.radius.le hk hf.toSolution ht hb ?_
  filter_upwards [ae_regularTimes T t] with s hs
  have hu : s ∈ regularTimes T U := ⟨Icc_subset_Icc le_rfl ht.2 hs.1,hs.2⟩
  have he : freeX ε (s-t) y v - freeX ε (s-t) x v = y-x := add_sub_add_right_eq_sub ..
  rw [abs_sub_comm,mul_right_comm]
  simpa only [he] using hr s hu (freeX ε (s-t) x v) (freeX ε (s-t) y v) (by rwa [he])

/-- Sharp velocity decay for the spatial derivative of the integrated
density. At all pre-focus times the derivative exists, including at
the initial time. -/
theorem action_derivative (h : Family ε T U B D G) :
    ∃ C > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F → Classical.Regularity ε T F →
      ∀ t ∈ Ico 0 T, ∀ x v, DifferentiableAt ℝ (fun y => action ε F t y v) x ∧
        ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ C * bracket v ^ (-transportB) := by
  obtain ⟨C,hC,hc⟩ := action_lipschitz h
  obtain ⟨_,_,hb⟩ := uniform h.knudsen h.focus h.reach h.upper h.radius h.size h.regular
  refine ⟨C,hC,?_⟩
  intro a H F hm hr t ht x v
  have hl := hc hm t ⟨ht.1,ht.2.le.trans h.reach⟩ x
  obtain ⟨ha,_,δ,d,hδ,hd,hh,hf⟩ := hm
  refine ⟨((hb ha hδ hd hh hf hr).action_derivative _ ht x v).1,?_⟩
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg hC.le
    (Real.rpow_nonneg (bracket_pos _).le _)) ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  rw [Real.norm_eq_abs]
  exact hl y hy.le v

/-- High-velocity control of the gradient of the absorption multiplier. -/
theorem coefficient_derivative (h : Family ε T U B D G) :
    ∃ C > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F → Classical.Regularity ε T F →
      ∀ t ∈ Ico 0 T, ∀ x v, DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x ∧
        ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ C * bracket v ^ (-transportB) := by
  obtain ⟨C,hC,hc⟩ := action_derivative h
  have hε := h.knudsen
  refine ⟨Real.exp (T/ε^2) * (ε^2)⁻¹ * C,by positivity,?_⟩
  intro a H F hm hr t ht x v
  obtain ⟨hd,hg⟩ := hc hm hr t ht x v
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have hn := Perturb.action_nonneg hf ⟨ht.1,ht.2.le.trans h.reach⟩ x v
  simpa only [mul_assoc] using Perturb.coefficient_derivative (T := T) hn hd hg

/-- The solution gradient itself has the same spatial localization as
the finite differences. No lower bound on the distance to the focus
is needed in this estimate. -/
theorem solution_gradient (h : Family ε T U B D G) :
    ∃ C > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ Icc 0 U, ∀ x v,
        ‖fderiv ℝ (fun y => F t y v) x‖ ≤
          C * (narrow ε T decayQ t x v + tails x v) := by
  obtain ⟨K,hK,L,hL,hl⟩ := increments h
  have hK' := zero_lt_one.trans_le hK
  refine ⟨257*L*K,by positivity,?_⟩
  intro a H F hm t ht x v
  have hn := narrow_pos ε T decayQ t x v
  have hw := tails_pos x v
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  have hc : Continuous (fun y : Vel => bracket v ^ transportB * ‖y-x‖) := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds
    (by simp : bracket v ^ transportB * ‖x-x‖ < 1))] with y hy
  have hs := (le_mul_of_one_le_left (norm_nonneg (y-x))
    (Real.one_le_rpow (bracket_one v) transportB_pos.le)).trans hy.le
  rw [Real.norm_eq_abs,abs_sub_comm]
  refine (hl hm t ht x y hs v).trans ?_
  have hz : both ε T K t x y v ≤ 257*K*(narrow ε T decayQ t x v + tails x v) := by
    have hw' := mul_le_mul_of_nonneg_left (tails_shift hs v) hK'.le
    unfold both localWeight
    linarith only [hw',narrow_shift (ε := ε) (T := T) (t := t) hy.le,
      mul_le_mul_of_nonneg_right hK hn.le,mul_nonneg hK'.le hw.le]
  exact (mul_le_mul_of_nonneg_left hz (show 0 ≤ L * ‖y-x‖ by positivity)).trans_eq (by ring)

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
