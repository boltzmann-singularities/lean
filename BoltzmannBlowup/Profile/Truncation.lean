module

public import BoltzmannBlowup.Profile.SpeedError
public import BoltzmannBlowup.Profile.Geometry
public import BoltzmannBlowup.Characteristics.InstantGain
public import BoltzmannBlowup.Data.Analytic

/-!
# The two radial cutoffs in (2.9)

Section 2.7, `eq:profile`. The estimate `slab_gaussian_bound` keeps
the time scale in the Gaussian. Above τ⁻² it implies decay by one
additional inverse power of the bracket. `GasBall.truncated_frequency_error`
bounds the cost of both cutoffs and the change of relative speed at once,
uniformly for |x| ≤ 1. For the fixed point D = 2d.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set Topology

namespace BoltzmannBlowup

variable {k : Kernel} {f : Gas} {D t τ : ℝ} {x : Vel}

private theorem slab_gaussian_exponent (hτ : 0 < τ) (ht : t ≤ 1 - τ / 2)
    (hx : ‖x‖ ≤ 1) (w : Vel) :
    τ ^ 2 * ‖w‖ ^ 2 ≤ 8 * (1 + ‖focusY t x w‖ ^ 2) := by
  have ht' : 0 ≤ 1 - t := by linarith only [ht, hτ]
  have h : τ / 2 * ‖w‖ ≤ 1 + ‖focusY t x w‖ := by
    have he := norm_sub_le (focusY t x w) x
    rw [focusY, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'] at he
    unfold focusY
    linarith only [hx, he, mul_le_mul_of_nonneg_right ht (norm_nonneg w)]
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (1 - ‖focusY t x w‖)]

/-- The Gaussian on the moving slab has decay exp(−τ²r²/8) up to
a numerical factor, uniformly on the spatial unit ball. -/
theorem slab_gaussian_bound (hτ : 0 < τ) (ht : t ≤ 1 - τ / 2) (hx : ‖x‖ ≤ 1) (w : Vel) :
    exp (-‖focusY t x w‖ ^ 2) ≤ exp 1 * exp (-(τ ^ 2 * ‖w‖ ^ 2 / 8)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [slab_gaussian_exponent hτ ht hx w]

private theorem gaussian_inverse_bracket (hτ : 0 < τ) (ht : t ≤ 1 - τ / 2)
    (hx : ‖x‖ ≤ 1) {w : Vel} (hw : (τ ^ 2)⁻¹ < ‖w‖) :
    exp (-‖focusY t x w‖ ^ 2) ≤ 9 / bracket w := by
  have hU : bracket w ≤ 1 + ‖w‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [norm_nonneg w]⟩
  have hr : 1 ≤ τ ^ 2 * ‖w‖ :=
    (mul_inv_cancel₀ (by positivity : τ ^ 2 ≠ 0)).ge.trans
      (mul_le_mul_of_nonneg_left hw.le (sq_nonneg _))
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (bracket_pos _)]
  linarith only [hU, mul_le_mul_of_nonneg_right hr (norm_nonneg w),
    slab_gaussian_exponent hτ ht hx w, sq_nonneg ‖focusY t x w‖,
    Real.add_one_le_exp (‖focusY t x w‖ ^ 2)]

/-- The part r < 1 of the radial frequency is bounded by D times
the volume of the unit ball. -/
theorem GasBall.small_radius_frequency (hf : GasBall k D f) (t : ℝ) (x : Vel) :
    |∫ w in {w : Vel | ‖w‖ < 1}, ‖w‖ ^ k.γ * f t x w| ≤ D * volume.real (Metric.ball (0 : Vel) 1) := by
  rw [show {w : Vel | ‖w‖ < 1} = Metric.ball (0 : Vel) 1 by
    ext; simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right], ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun w hw => ?_
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _ _ _))]
  refine (mul_le_of_le_one_left (hf.nonneg t x w)
    (Real.rpow_le_one (norm_nonneg w) hw.le k.nonneg)).trans ?_
  exact (hf.le _ _ _).trans (mul_le_of_le_one_right hf.radius_nonneg (envelope_le_one _ _ _ _))

/-- Above τ⁻² the radial integral has a fixed integrable fourth-power
majorant, even for γ = 1. -/
theorem GasBall.large_radius_frequency (hf : GasBall k D f) (hτ : 0 < τ)
    (ht : t ≤ 1 - τ / 2) (hx : ‖x‖ ≤ 1) :
    |∫ w in {w : Vel | (τ ^ 2)⁻¹ < ‖w‖}, ‖w‖ ^ k.γ * f t x w| ≤
      D * 9 * ∫ w : Vel, 1 / bracket w ^ 4 := by
  let A := {w : Vel | (τ ^ 2)⁻¹ < ‖w‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_norm
  have hD := hf.radius_nonneg
  have hi := fourth_tail_integrable.const_mul (D * 9)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s := A)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hA] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _ _ _))]
    have hB : ‖w‖ ^ k.γ * profile k w ≤ 1 / bracket w ^ 3 := by
      have h := speed_profile_shift k 0 w
      simp only [norm_zero, zero_sub, norm_neg, add_zero, one_mul] at h
      exact h.trans (profile_le_cubic _ _)
    refine (mul_le_mul_of_nonneg_left (hf.le _ _ _) (Real.rpow_nonneg (norm_nonneg w) k.γ)).trans ?_
    rw [envelope, mul_left_comm, ← mul_assoc (‖w‖ ^ k.γ)]
    have hU := bracket_pos w
    have h := mul_le_mul hB (gaussian_inverse_bracket hτ ht hx hw) (exp_pos _).le (by positivity)
    exact (mul_le_mul_of_nonneg_left h hD).trans_eq (by ring)
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun w => by positivity) hi

/-- The unnormalised error in restricting to 1 ≤ r ≤ τ⁻² and replacing
the speed factor by r^γ is bounded by a numerical multiple of D. -/
theorem GasBall.truncated_frequency_error (hf : GasBall k D f) (hτ : 0 < τ) (hsmall : τ ≤ 1)
    (ht : t ≤ 1 - τ / 2) (hx : ‖x‖ ≤ 1) {v : Vel} (hv : ‖v‖ ≤ 1) :
    |loss k f t x v -
      (∫ w in {w : Vel | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (τ ^ 2)⁻¹}, ‖w‖ ^ k.γ * f t x w)| ≤
      D * (16 * π + volume.real (Metric.ball (0 : Vel) 1) +
        9 * ∫ w : Vel, 1 / bracket w ^ 4) := by
  let G := fun w : Vel => ‖w‖ ^ k.γ * f t x w
  let S := {w : Vel | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (τ ^ 2)⁻¹}
  let A := {w : Vel | ‖w‖ < 1}
  let B := {w : Vel | (τ ^ 2)⁻¹ < ‖w‖}
  have ht' : t ≠ 1 := by linarith only [ht, hτ]
  have hi : Integrable G := by simpa only [G, zero_sub, norm_neg] using hf.loss_integrable ht' x 0
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_norm
  have he : Sᶜ = A ∪ B := by
    ext w
    simp only [S, A, B, mem_compl_iff, mem_ofPred_eq, mem_union, ← not_le]
    tauto
  have hR : 1 ≤ (τ ^ 2)⁻¹ :=
    one_le_inv₀ (by positivity : 0 < τ ^ 2) |>.mpr (pow_le_one₀ hτ.le hsmall)
  have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    not_lt_of_ge hR (lt_trans (show (τ ^ 2)⁻¹ < _ from hb) ha)
  have hcut : (∫ w, G w) - (∫ w in S, G w) = (∫ w in A, G w) + (∫ w in B, G w) := by
    rw [← integral_add_compl hS hi, add_sub_cancel_left, he,
      setIntegral_union hd hB hi.integrableOn hi.integrableOn]
  refine (abs_sub_le _ (∫ w, G w) _).trans ?_
  rw [hcut]
  have h₁ := (hf.radial_frequency_error ht' x v).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hf.radius_nonneg hv)
      (by positivity : 0 ≤ 16 * π))
  have h₂ := (abs_add_le (∫ w in A, G w) (∫ w in B, G w)).trans
    (add_le_add (hf.small_radius_frequency t x) (hf.large_radius_frequency hτ ht hx))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end BoltzmannBlowup
