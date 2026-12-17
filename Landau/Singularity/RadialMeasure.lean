module

public import Landau.Singularity.RadialTrace
public import Landau.Kernel.Sizes
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Coulomb integrals at the focus

The trace formula of §4.3 uses three-dimensional polar coordinates.
Here `integral_radial_coulomb` records the full measure factor.
The relative error in `eq:profile` gains a half power of the bracket,
so that `traceErrorWeight` dominates the error. It is integrable even
at zero, with exact integral `8π`.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

/-- Reduction of radial Coulomb integrability to a one-dimensional moment. -/
theorem integrable_radial_coulomb (F : ℝ → ℝ) :
    Integrable (fun v : Vel => ‖v‖⁻¹ * F ‖v‖) ↔
      IntegrableOn (fun r => r * F r) (Ioi (0 : ℝ)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := fun r => r⁻¹ * F r),
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  refine integrableOn_congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul]
  field_simp

/-- Polar coordinates with the area of the unit sphere in Euclidean three-space. -/
theorem integral_radial_coulomb (F : ℝ → ℝ) :
    (∫ v : Vel, ‖v‖⁻¹ * F ‖v‖) = 4 * π * ∫ r in Ioi (0 : ℝ), r * F r := by
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  rw [integral_fun_norm_addHaar (volume : Measure Vel) (fun r => r⁻¹ * F r),
    show Module.finrank ℝ Vel = 3 by simp [Vel], hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  have he : (∫ r in Ioi (0 : ℝ), r ^ 2 * (r⁻¹ * F r)) = ∫ r in Ioi (0 : ℝ), r * F r := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    have hp : 0 < r := hr
    field_simp
  rw [he]
  push_cast
  ring

private theorem phi_le_square (r : ℝ) :
    phi r ≤ 1 / (1 + r ^ 2) ^ 2 := by
  rw [phi, tail, inv_pow, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)

  exact pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide)

private theorem incoming_le_square {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    incoming s r ≤ 1 / (1 + (s * r) ^ 2) ^ 2 := by
  have hd : s * r ≤ s * r * D (R r) :=
    le_mul_of_one_le_right (by positivity) (one_le_D (one_le_R _))
  refine (mul_le_of_le_one_right (mul_pos (B_pos (R_pos r)) (phi_pos _)).le
    (exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_R _)))).trans ?_
  refine (mul_le_of_le_one_left (phi_pos _).le (B_le_one (one_le_R r))).trans ?_
  refine (phi_le_square _).trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (by positivity) hd 2) 1) 2

/-- Absolute convergence of the free contribution at every positive remaining time. -/
theorem integrableOn_incoming {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r => r * incoming s r) (Ioi (0 : ℝ)) := by
  have hg := (integrable_inv_one_add_sq.comp_mul_left' hs.ne').const_mul s⁻¹
  refine hg.integrableOn.mono' (continuous_id.mul (continuous_incoming s)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [Real.norm_of_nonneg (mul_pos hr' (incoming_pos s r)).le]
  refine (mul_le_mul_of_nonneg_left (incoming_le_square hs hr') hr'.le).trans ?_
  field_simp
  nlinarith [sq_nonneg (s * r - 1)]

/-- Absolute convergence after passing to all three dimensions. -/
theorem integrable_incoming {s : ℝ} (hs : 0 < s) :
    Integrable (fun v : Vel => ‖v‖⁻¹ * incoming s ‖v‖) :=
  (integrable_radial_coulomb _).mpr (integrableOn_incoming hs)

/-- Uniform radial majorant for the remainder in `eq:profile` at the origin. -/
def traceErrorWeight (v : Vel) : ℝ :=
  ‖v‖⁻¹ * (1 + ‖v‖ ^ 2) ^ (-(5 / 4) : ℝ)

/-- The gain in `eq:profile` is precisely sufficient for this integrable bound. -/
theorem weighted_incoming_le_error (s : ℝ) (v : Vel) :
    ‖v‖⁻¹ * incoming s ‖v‖ * (bracket v) ^ (-(1 / 2) : ℝ) ≤ traceErrorWeight v := by
  have hr := bracket_pos v
  have h : incoming s ‖v‖ ≤ 1 / (bracket v) ^ 2 :=
    (incoming_le_B s _).trans (Kernel.B_le_inv_sq hr)
  rw [mul_assoc, traceErrorWeight]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ bracket v ^ (-(1 / 2) : ℝ))).trans_eq ?_
  rw [← bracket_sq v, ← Real.rpow_two, ← Real.rpow_mul hr.le, one_div, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr]
  norm_num

private theorem primitive_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => -2 * (1 + x ^ 2) ^ (-(1 / 4) : ℝ))
      (r * (1 + r ^ 2) ^ (-(5 / 4) : ℝ)) r := by
  have hp : 0 < 1 + r ^ 2 := by positivity
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using! ((hasDerivAt_id' r).pow 2).const_add 1
  refine ((h.rpow_const (p := -(1 / 4 : ℝ)) (.inl hp.ne')).const_mul (-2)).congr_deriv ?_
  rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4) by norm_num]
  ring

private theorem primitive_tendsto :
    Tendsto (fun x : ℝ => -2 * (1 + x ^ 2) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))).const_mul (-2 : ℝ)
  simpa only [mul_zero, Function.comp_def] using hh

/-- The radial error weight is absolutely integrable. -/
theorem integrable_traceErrorWeight : Integrable traceErrorWeight := by
  apply (integrable_radial_coulomb (fun r => (1 + r ^ 2) ^ (-(5 / 4) : ℝ))).mpr
  refine integrableOn_Ioi_deriv_of_nonneg' (fun r _ => primitive_deriv r) ?_ primitive_tendsto
  exact fun r hr => mul_nonneg (le_of_lt hr) (by positivity)

/-- Its mass evaluates to eight times π, independently of s. -/
theorem integral_traceErrorWeight : (∫ v, traceErrorWeight v) = 8 * π := by
  rw [show traceErrorWeight = fun v : Vel => ‖v‖⁻¹ * (1 + ‖v‖ ^ 2) ^ (-(5 / 4) : ℝ) by rfl,
    integral_radial_coulomb (fun r => (1 + r ^ 2) ^ (-(5 / 4) : ℝ)),
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => primitive_deriv r)
      (fun _ hr => mul_nonneg (le_of_lt hr) (by positivity)) primitive_tendsto]
  norm_num
  ring

end Landau.Singularity
