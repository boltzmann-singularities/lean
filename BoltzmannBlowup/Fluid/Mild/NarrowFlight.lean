module

public import BoltzmannBlowup.Fluid.Mild.Projection

/-!
# Narrow density along a fast characteristic

Section 6, `sec:conclude`, `eq:error`. Interchanging time and velocity
keeps the relative speed in the denominator. Projection first gives
a factor of the shell width, and the remaining inverse-speed
convolution is subcritical at zero and integrable at infinity.
The main declaration is `narrow_flight_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- A bound for a density integrated in time from individual time integrals
and a single integrable velocity bound. -/
theorem density_by_velocity {f : ℝ → Vel → ℝ} {g : Vel → ℝ} {C : ℝ}
    {μ : Measure ℝ} [SFinite μ] (hm : Measurable (Function.uncurry f))
    (hg : IntegralBound volume g C)
    (hf : ∀ᵐ w ∂volume, IntegralBound μ (fun s => f s w) (g w)) :
    IntegralBound μ (fun s => mass (f s)) C := by
  let F := fun s w => ENNReal.ofReal |f s w|
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p => ENNReal.ofReal |Function.uncurry f p|)
    fun_prop
  refine ⟨hg.nonneg,?_⟩
  calc
    _ ≤ ∫⁻ s, ∫⁻ w, F s w ∂volume ∂μ := by
      refine lintegral_mono fun s => ?_
      simpa only [Real.eNorm_eq_ofReal_abs, mass, F] using
        eNorm_integral_le_lintegral_eNorm (μ := volume) (f s)
    _ = _ := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ _ := by
      refine le_trans (lintegral_mono_ae ?_) hg.le
      filter_upwards [hf] with w hw
      exact hw.le.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))

/-- The narrow centre on a characteristic is affine with the relative speed. -/
theorem center_line (ε T t s : ℝ) (x v w : Vel) :
    (bracket w ^ transportB) • Y ε T s (freeX ε (s - t) x v) w =
      (bracket w ^ transportB) • Y ε T 0 (freeX ε (-t) x v) w +
        s • ((bracket w ^ transportB / ε) • (v - w)) := by
  rw [smul_smul, show s * (bracket w ^ transportB / ε) =
    bracket w ^ transportB * (s / ε) by ring, ← smul_smul, ← smul_add]
  congr 1
  unfold Y freeX
  rw [sub_zero, sub_div, sub_div, neg_div, sub_smul, sub_smul, neg_smul, smul_sub]
  abel

/-- For all velocities other than the characteristic velocity, the full time
integral of the narrow profile gains the width over the relative speed. -/
theorem narrow_time {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T t : ℝ) (x v w : Vel), w ≠ v →
      IntegralBound volume (fun s => narrow ε T decayP s (freeX ε (s - t) x v) w)
        (A * (‖w - v‖ ^ (-(1 : ℝ)) * bracket w ^ (-(decayP + transportB)))) := by
  obtain ⟨C,hC,hc⟩ := projected_eight
  refine ⟨C * ε,by positivity,fun T t x v w hw => ?_⟩
  have hp := bracket_pos w
  let r := bracket w ^ transportB / ε
  have hr : 0 < r := by unfold r; positivity
  have hd : r • (v - w) ≠ 0 := smul_ne_zero hr.ne' (sub_ne_zero.mpr hw.symm)
  have h := (hc ((bracket w ^ transportB) • Y ε T 0 (freeX ε (-t) x v) w)
    (r • (v - w)) hd).const_mul (by positivity : 0 ≤ bracket w ^ (-decayP))
  simp only [narrow,center_line]
  refine h.enlarge ?_
  rw [norm_smul,Real.norm_of_nonneg hr.le,norm_sub_rev,Real.rpow_neg_one,
    neg_add,Real.rpow_add hp,Real.rpow_neg hp.le transportB, mul_inv]
  unfold r
  rw [inv_div, div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- Measurability for both orders of integration in the fast-flight calculation. -/
theorem measurable_narrow_line (ε T t : ℝ) (x v : Vel) :
    Measurable (Function.uncurry (fun s => narrow ε T decayP s (freeX ε (s - t) x v))) :=
  ((continuous_narrow ε T decayP).comp
    (show Continuous (fun p : ℝ × Vel => (p.1, freeX ε (p.1 - t) x v, p.2)) by
      unfold freeX
      fun_prop)).measurable

/-- Time and velocity integrated bound for the narrow profile. -/
theorem narrow_flight_integral {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T t : ℝ) (x v : Vel),
      IntegralBound (volume.restrict (Icc 0 t))
        (fun s => mass (narrow ε T decayP s (freeX ε (s - t) x v)))
        (D * bracket v ^ (-transportB)) := by
  obtain ⟨C,hC,hc⟩ := narrow_time hε
  obtain ⟨A,hA,ha⟩ := convolution_integrable zero_le_one (by norm_num)
    (by norm_num [decayP,transportB] : 3 < decayP + transportB)
  refine ⟨C * A,by positivity,fun T t x v => ?_⟩
  refine (density_by_velocity (measurable_narrow_line ε T t x v) ((ha v).const_mul hC.le)
    ?_).enlarge ?_
  · filter_upwards [volume.ae_ne v] with w hw
    exact (hc T t x v w hw).restrict _
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay_mono transportB_lt_one.le v) (by positivity)

end BoltzmannBlowup.Fluid.Mild
