module

public import BoltzmannBlowup.Fluid.UniformPerturb.LocalGain

/-!
# Spatially localized estimates on the prepared data

The pulses of `eq:datum` use the narrow derivative estimate for
sub-width increments and the undifferentiated estimate on larger
increments. The regular family has rapid decay in both variables.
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

open BoltzmannBlowup.Regular (bracket_le_norm)

/-- The narrow profile changes by at most a constant across one width. -/
theorem narrow_shift (h : bracket v ^ transportB * ‖y-x‖ ≤ 1) :
    narrow ε T decayQ t y v ≤ 256 * narrow ε T decayQ t x v := by
  let a := fun z => (bracket v ^ transportB) • Y ε T t z v
  have he : ‖a y - a x‖ ≤ 1 := by
    unfold a Y freeX
    rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)]
    exact h
  have hle : bracket (a x) ≤ 2 * bracket (a y) := by
    linarith only [he, bracket_triangle (a x) (a y), bracket_one (a y)]
  have hpow := decay_compare (bracket_pos _) (bracket_pos _) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) ≤ 8) hle
  rw [show (2:ℝ) ^ (8:ℝ) = 256 by norm_num] at hpow
  rw [narrow,narrow,mul_left_comm (256:ℝ)]
  exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (bracket_pos v).le _)

private theorem large_step (h : 1 ≤ bracket v ^ transportB * ‖y-x‖) (ε T t : ℝ) (z : Vel) :
    narrow ε T decayP t z v ≤ ‖y-x‖ * narrow ε T decayQ t z v := by
  refine (le_mul_of_one_le_left (narrow_pos ..).le h).trans ?_
  rw [mul_comm _ ‖y-x‖,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [narrow,narrow,← mul_assoc,← Real.rpow_add (bracket_pos v)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (bracket_one v) (by norm_num [transportB,decayP,decayQ]))
    (Real.rpow_nonneg (bracket_pos _).le _)

/-- Finite differences of the free pulse, without a velocity tail. -/
theorem free_increment {δ : ℝ} {d : Bool} (hδ : 0 ≤ δ) (hh : Pulse.Bounds ε T δ d H)
    (t : ℝ) (x y v : Vel) :
    |H t x v - H t y v| ≤ 768*δ*‖y-x‖ *
      (narrow ε T decayQ t x v + narrow ε T decayQ t y v) := by
  have hx := narrow_pos ε T decayQ t x v
  have hy := narrow_pos ε T decayQ t y v
  rcases le_total (bracket v ^ transportB * ‖y-x‖) 1 with hs | hs
  · have hd := spatial_differentiable ((hh.smooth t).differentiable (by simp)) v
    have hg (z : Vel) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
        ‖fderiv ℝ (fun w => H t w v) z‖ ≤ 3*δ*(256*narrow ε T decayQ t x v) := by
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact (free_derivative hh t z v).trans (mul_le_mul_of_nonneg_left
        (narrow_shift ((mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg
          (bracket_pos _).le _)).trans hs)) (by positivity))
    have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hg (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall,dist_eq_norm])
    rw [Real.norm_eq_abs,abs_sub_comm] at h
    linarith only [h,show 0 ≤ δ*‖y-x‖*narrow ε T decayQ t y v by positivity]
  · have hd (z : Vel) : |H t z v| ≤ δ * (‖y-x‖ * narrow ε T decayQ t z v) := by
      rw [abs_of_nonneg (hh.nonneg ..)]
      exact (hh.value ..).trans (mul_le_mul_of_nonneg_left (large_step hs ..) hδ)
    refine (abs_sub ..).trans ((add_le_add (hd x) (hd y)).trans ?_)
    rw [← mul_add,← mul_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hδ]) (norm_nonneg _)) (by positivity)

private theorem rapid_critical (x v : Vel) :
    ((1 + ‖(x,v)‖) ^ 5)⁻¹ ≤ critical x v := by
  have hv := bracket_pos v
  have h₁ : bracket v ≤ 1 + ‖(x,v)‖ := by
    rw [Prod.norm_def]
    exact (bracket_le_norm _).trans (add_le_add_right (le_max_right ..) _)
  have h₂ : bracket ((bracket v)⁻¹ • x) ≤ 1 + ‖(x,v)‖ := by
    refine (bracket_le_norm _).trans (add_le_add_right ?_ _)
    rw [Prod.norm_def,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hv).le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (bracket_one v))).trans (le_max_left ..)
  rw [critical,broad,Real.rpow_neg_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (decay_mono (show 3+transportB ≤ 4 by norm_num [transportB]) v)
      (inv_pos.mpr (bracket_pos _)).le)
  rw [Real.rpow_neg hv.le,Real.rpow_ofNat,← mul_inv]
  refine inv_anti₀ (by have := bracket_pos ((bracket v)⁻¹ • x); positivity) ?_
  exact (mul_le_mul (pow_le_pow_left₀ hv.le h₁ 4) h₂ (bracket_pos _).le
    (by positivity)).trans_eq (pow_succ _ 4).symm

/-- The same critical tail bounds the regular spatial derivative
uniformly in the preparation parameter. -/
theorem background_gradient (hg : Regular.RegularFamily ε U G) :
    ∃ E > (0:ℝ), ∀ a ∈ Regular.parameters ε, ∀ t ∈ Icc 0 U, ∀ x v,
      ‖fderiv ℝ (fun y => G a t y v) x‖ ≤ E * critical x v := by
  obtain ⟨E,hE,he⟩ := hg.decay 1 5
  refine ⟨E+1,by positivity,fun a ha t ht x v => ?_⟩
  have hs := hg.phase a ha t ht
  have hf := spatial_differentiable (hs.differentiable (by simp)) v x
  let R := fun y w => G a t y w - M w
  have hd : ContDiff ℝ ∞ (Function.uncurry R) := hs.sub (contDiff_M.comp contDiff_snd)
  rw [← (hf.hasFDerivAt.sub_const (M v)).fderiv]
  refine (spatial_le_phase (hd.differentiable (by simp)) x v).trans ?_
  rw [← norm_iteratedFDeriv_one]
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right zero_le_one) (rapid_critical x v)
    (by positivity) (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact he a ha t ht (x,v)

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
