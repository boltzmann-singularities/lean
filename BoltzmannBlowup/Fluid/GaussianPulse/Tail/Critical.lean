module

public import BoltzmannBlowup.Fluid.Pulse.Observable
public import BoltzmannBlowup.Fluid.Pulse.Decay

/-!
# Divergence at the critical velocity weight

For the last line of §3 after `eq:data`, it is useful to keep the
borderline as well. In dimension three, changing variables v ↦ 2v
preserves the integral after multiplication by eight but strictly
increases the critical bracket weight. This proves nonintegrability
without a formula for the volume of a ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

private def critical (v : Vel) := bracket v ^ (-(3:ℝ))

private theorem critical_pos (v : Vel) : 0 < critical v :=
  Real.rpow_pos_of_pos (bracket_pos _) _

private theorem critical_cont : Continuous critical :=
  (show Continuous bracket by unfold bracket;fun_prop).rpow_const
    (fun v => Or.inl (bracket_pos v).ne')

private theorem critical_strict (v : Vel) :
    critical v < (2:ℝ)^3 * critical ((2:ℝ) • v) := by
  have hp := bracket_pos v
  have hq := bracket_pos ((2:ℝ) • v)
  have hb : bracket ((2:ℝ) • v) < 2 * bracket v := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [bracket,bracket,norm_smul_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
      mul_pow 2 (Real.sqrt _),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith
  rw [critical,critical,Real.rpow_neg hp.le,Real.rpow_neg hq.le,
    Real.rpow_ofNat,Real.rpow_ofNat,← one_div,← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact pow_lt_pow_left₀ hb hq.le (by norm_num)

/-- The critical inverse cube of the velocity bracket has infinite integral. -/
theorem inverse_cube_not_integrable :
    ¬ Integrable (fun v : Vel => bracket v ^ (-(3:ℝ))) := by
  intro h
  change Integrable critical at h
  let g := fun v : Vel => (2:ℝ)^3 * critical ((2:ℝ) • v)
  have hc : Continuous g :=
    continuous_const.mul (critical_cont.comp
      (show Continuous (fun x : Vel => (2:ℝ) • x) by fun_prop))
  have hi : Integrable g :=
    (h.comp_smul (by norm_num : (2:ℝ) ≠ 0)).const_mul _
  have hs : 0 < ∫ v, g v - critical v :=
    integral_pos_of_integrable_nonneg_ne_zero (hc.sub critical_cont) (hi.sub h)
      (fun v => (sub_pos.mpr (critical_strict v)).le) (sub_pos.mpr (critical_strict 0)).ne'
  unfold g at hs hi
  rw [integral_sub hi h,integral_const_mul,integral_scale (by norm_num : (0:ℝ) < 2),
    smul_eq_mul,mul_inv_cancel_left₀ (by norm_num : (2:ℝ)^3 ≠ 0),sub_self] at hs
  exact (lt_irrefl _) hs

/-- A critical lower bound outside a bounded set forces divergence of the
extended integral. This comparison does not need measurability of the majorant. -/
theorem diverges_of_critical {F : Vel → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ v in cobounded Vel, ENNReal.ofReal (c * bracket v ^ (-(3:ℝ))) ≤ F v) :
    ∫⁻ v, F v = ⊤ := by
  obtain ⟨R,_,hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:Vel)).eventually_iff.mp hl
  let s := Metric.closedBall (0:Vel) R
  let g := s.indicator (fun _ => ENNReal.ofReal c)
  have hg : Measurable g := measurable_const.indicator measurableSet_closedBall
  have hfin : (∫⁻ v, g v) ≠ ⊤ := by
    unfold g s
    rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hu (v : Vel) : ENNReal.ofReal (c * critical v) ≤ F v + g v := by
    by_cases hv : v ∈ s
    · refine le_add_left ?_
      rw [show g v = ENNReal.ofReal c from indicator_of_mem hv _]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc.le
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)))
    exact le_add_right (hR hv)
  have he := lintegral_mono (μ := volume) hu
  rw [lintegral_add_right _ hg] at he
  by_contra h
  have hi : Integrable (fun v => c * critical v) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (continuous_const.mul critical_cont).aestronglyMeasurable
      (.of_forall fun v => mul_nonneg hc.le (critical_pos v).le)).mp
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,hfin⟩) he)
  exact inverse_cube_not_integrable ((hi.const_mul c⁻¹).congr
    (.of_forall fun v => inv_mul_cancel_left₀ hc.ne' (critical v)))

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
