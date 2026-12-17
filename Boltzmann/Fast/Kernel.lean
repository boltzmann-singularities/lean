module

public import Boltzmann.Fast.Integration
public import Boltzmann.Fast.Measurability
public import Boltzmann.Fast.Similarity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# An integrable kernel for time orders strictly below k

In the final majorant of §5, a velocity factor of order at most k − 1
leaves decay of order q = p + 1 − k. Even at the focus the velocity
kernel then has radial degree α − 2 including the Jacobian. We use the
same estimates in the proof of joint smoothness off the focus.

Section 5 (`sec:limit`). See `Fast.integrand_le_kernel` and `Fast.integrable_pair`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open MeasureTheory Set Filter Topology

/-- The minimum decay exponent used for the integrable collision terms. -/
def residue (p γ s : ℝ) : ℝ := p + 1 - (k p γ s : ℝ)

/-- Angularly integrated majorant in the shifted relative velocity. -/
def kernel (p γ s : ℝ) (N : Bool) (w : Vel) : ℝ :=
  ‖w‖ ^ γ * slowWeight s N ‖w‖ * bracket w ^ (-residue p γ s)

variable {p γ s q B M : ℝ} {N : Bool} {f g : Vel → ℝ}

/-- The decay margin is positive for every admissible parameter tuple. -/
theorem residue_pos (hp : Parameters p γ s N) : 0 < residue p γ s := by
  have ha := hp.alpha_lt_one
  unfold alpha at ha
  unfold residue
  linarith only [ha, hp.d_gt]

/-- The borderline logarithm is integrable against the remaining power. -/
theorem integrable_kernel (hp : Parameters p γ s N) : Integrable (kernel p γ s N) := by
  have hfar : IntegrableOn (fun z : Vel =>
      ‖z‖ ^ (alpha p γ s - 4) * Real.log ‖z‖ ^ nu N s) (exterior 4) := by
    have h := integrableOn_slow_error_space hp.alpha_lt_one (le_refl (1 : ℝ))
      (by norm_num : (1 : ℝ) ≤ 4) (le_refl 1) (nu N s)
    rw [Nat.cast_one, min_self, show alpha p γ s - 3 - 1 = alpha p γ s - 4 by ring] at h
    exact h
  have hm : Measurable (kernel p γ s N) := by
    unfold kernel slowWeight bracket
    fun_prop
  refine (((integrable_localPower hp.γ_gt 4).const_mul (nearCoeff p γ s N 4)).add
    (((integrable_indicator_iff (measurableSet_exterior _)).mpr hfar).const_mul 8)).mono'
      hm.aestronglyMeasurable ?_
  filter_upwards with w
  have hw := slowWeight_pos s N (norm_nonneg w)
  have hb := bracket_pos w
  have hn : 0 ≤ ‖w‖ ^ γ := by positivity
  unfold kernel
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  by_cases h : w ∈ exterior 4
  · have hw₄ : 4 < ‖w‖ := h
    rw [indicator_of_mem h]
    refine le_add_of_nonneg_of_le
      (mul_nonneg (nearCoeff_pos _ _ _ _ (by norm_num)).le (localPower_nonneg _ _ _)) ?_
    have hr : 0 < ‖w‖ := by linarith
    have hs := (slowWeight_bounds hp.s_nonneg hp.s_lt N (show 2 ≤ ‖w‖ by linarith)).2
    have hd := Real.rpow_le_rpow_of_nonpos hr (norm_le_bracket w)
      (neg_nonpos.mpr (residue_pos hp).le)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hs hn) hd (by positivity)
      (mul_nonneg hn (hw.le.trans hs))).trans_eq ?_
    rw [show alpha p γ s - 4 = γ + 2 * s + -residue p γ s by unfold alpha d residue; ring,
      Real.rpow_add hr, Real.rpow_add hr]
    ring
  · have hw₄ : ‖w‖ ≤ 4 := le_of_not_gt h
    rw [indicator_of_notMem h, mul_zero, add_zero, localPower,
      indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 4 + 2))]
    have h₀ := joint_near hp (i := 0) (j := k p γ s) (by simp)
      (show ‖(0 : Vel)‖ ≤ 1 by simp) hw₄ 1 0
    simp only [joint, slowBound_zero (by linarith [hp.p_gt] : 0 ≤ p), sub_zero,
      fastBound, W, H, Y, sub_self, zero_smul, add_zero,
      show bracket 0 = 1 by simp [bracket], Real.one_rpow, mul_one] at h₀
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hn hw.le)) h₀
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by unfold residue; linarith)

/-- Shifting the two inputs removes the output velocity from the formula. -/
theorem collision_shift (γ : ℝ) (μ : Measure ℝ) (f g : Vel → ℝ) (v : Vel) :
    collision γ μ f g v =
      collision γ μ (fun w => f (v + w)) (fun w => g (v + w)) 0 := by
  unfold collision slow
  rw [← integral_add_left_eq_self _ v]
  simp only [add_sub_cancel_left, sub_zero, zero_add, add_zero]

variable (L : AngularLaw s N)

/-- Pointwise kernel domination, after the angular cancellation. -/
theorem integrand_le_kernel (hp : Parameters p γ s N) (hf : VelocityJet (residue p γ s) M f)
    (hg : VelocityJet (residue p γ s) q g)
    (hB : ∀ a : ℝ, 0 ≤ a → (∫ ρ, angularCost a ρ ∂L.μ) ≤ B * slowWeight s N a) (z : Vel) :
    ‖integrand γ L.μ f g 0 z‖ ≤ M * (8 * q * B) * kernel p γ s N z := by
  have hs := Angular.norm_integral_increment_le L hB
    (hg.localBound (residue_pos hp).le (0, 0) ‖z‖) hp.γ_gt hp.γ_le (norm_nonneg _) z
  rw [← Angular.slow_eq] at hs
  rw [integrand, sub_zero, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf.value z) (by positivity))
    hs (norm_nonneg _) (mul_nonneg (by positivity)
      ((norm_nonneg _).trans (hf.value z)))).trans_eq ?_
  unfold kernel
  ring

/-- Absolute integrability of the Galilean-shifted velocity integral. -/
theorem integrable_pair (hp : Parameters p γ s N) (hf : VelocityJet (residue p γ s) M f)
    (hg : VelocityJet (residue p γ s) q g) : Integrable (integrand γ L.μ f g 0) := by
  have := angular_sFinite L
  obtain ⟨B, _, hB⟩ := L.cost_bound
  exact ((integrable_kernel hp).const_mul _).mono'
    (measurable_integrand _ _ hf.smooth.continuous.measurable
      hg.smooth.continuous.measurable _).aestronglyMeasurable
    (Eventually.of_forall (integrand_le_kernel L hp hf hg hB))

end Boltzmann.Fast
