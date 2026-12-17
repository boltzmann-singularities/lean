module

public import Landau.Singularity.IncomingVelocity
public import Landau.Singularity.TraceCutoff
public import Landau.Singularity.TraceLimit
public import Landau.Kernel.Radial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The bounded remainder in the radial trace

Changing variables to the bracket in the truncated integral of §4.3
gives the logarithmic primitive up to an integrable inverse-square
error. This yields a quantitative version of the leading term obtained
by rescaling and dominated convergence in `RadialTrace`.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory

namespace Landau.Singularity

/-- The bracket substitution in the truncated trace. -/
theorem trace_cutoff_substitution {m : ℝ} (hm : 0 ≤ m) :
    (∫ r in Ioc 0 m, r * B (R r)) = ∫ x in Ioc 1 (R m), x * B x := by
  have hm' : StrictMonoOn R (Icc 0 m) := by
    intro x hx y _ hxy
    exact sqrt_lt_sqrt (by positivity) (by nlinarith [hx.1])
  have him := continuous_R.continuousOn.image_Ioc_of_strictMonoOn hm hm'
  rw [R_zero] at him
  rw [← him, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
    (fun r _ => (R_hasDerivAt r).hasDerivWithinAt)
    (hm'.monotoneOn.mono Ioc_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r _
  simp only [smul_eq_mul]
  have := R_pos r
  field_simp

private theorem density_error {x : ℝ} (hx : 0 < x) :
    x * B x - Kernel.logDensity x ∈ Icc 0 (exp 1 / x ^ 2) := by
  have he : 0 < exp 1 + x := by positivity
  have hl := L_pos hx.le
  have h : x * B x - Kernel.logDensity x =
      exp 1 / (x * (exp 1 + x) * L x ^ (3 / 4 : ℝ)) := by
    unfold B Kernel.logDensity
    field_simp
    ring
  rw [h]
  refine ⟨by positivity, div_le_div_of_nonneg_left (exp_pos _).le (by positivity) ?_⟩
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) hx.le).trans
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_L hx.le) (by norm_num)))

private theorem inv_square_primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => -exp 1 * y⁻¹) (exp 1 / x ^ 2) x := by
  refine (((hasDerivAt_id' x).inv hx.ne').const_mul (-exp 1)).congr_deriv ?_
  field_simp

/-- After the bracket substitution, the error in the logarithmic
primitive is nonnegative and bounded by the integral of e/x². -/
theorem trace_primitive_error {m : ℝ} (hm : 1 ≤ m) :
    (∫ x in Ioc 1 m, x * B x) - (4 * L m ^ (1 / 4 : ℝ) - 4 * L 1 ^ (1 / 4 : ℝ))
      ∈ Icc 0 (exp 1) := by
  have hp := zero_lt_one.trans_le hm
  have hx : ∀ x ∈ Icc 1 m, 0 < x := fun _ h => zero_lt_one.trans_le h.1
  have h1 : IntegrableOn (fun x => x * B x) (Ioc 1 m) := by
    have hc : ContinuousOn (fun x => x * B x) (Icc 1 m) :=
      continuousOn_id.mul (B_continuousOn.mono hx)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntervalIntegrable Kernel.logDensity volume 1 m := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).mul
      ((L_continuousOn.mono (fun x h => (hx x h).le)).rpow_const fun _ _ =>
        Or.inr (by norm_num))) ?_
    intro x h
    have := hx x h
    have := L_pos (hx x h).le
    change (exp 1 + x) * L x ^ (3 / 4 : ℝ) ≠ 0
    positivity
  have h3 : IntervalIntegrable (fun x : ℝ => exp 1 / x ^ 2) volume 1 m := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun x h => pow_ne_zero _ (hx x h).ne'
  have he : (∫ x in Ioc 1 m, Kernel.logDensity x) =
      4 * L m ^ (1 / 4 : ℝ) - 4 * L 1 ^ (1 / 4 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hm]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 4 * L x ^ (1 / 4 : ℝ)) ?_ h2
    rw [uIcc_of_le hm]
    exact fun x h => Kernel.log_primitive_deriv (hx x h).le
  have he' : (∫ x in Ioc 1 m, exp 1 / x ^ 2) ≤ exp 1 := by
    rw [← intervalIntegral.integral_of_le hm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => -exp 1 * y⁻¹) _ h3]
    · rw [inv_one, mul_one, neg_mul]
      linarith [mul_pos (exp_pos 1) (inv_pos.mpr hp)]
    · rw [uIcc_of_le hm]
      exact fun x h => inv_square_primitive (hx x h)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp h2
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp h3
  rw [← he, ← integral_sub h1 hi]
  exact ⟨setIntegral_nonneg measurableSet_Ioc (fun _ h =>
      (density_error (zero_lt_one.trans h.1)).1),
    (setIntegral_mono_on (h1.sub hi) hj measurableSet_Ioc
      (fun _ h => (density_error (zero_lt_one.trans h.1)).2)).trans he'⟩

private theorem quarter_le_four {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    L x ^ (1 / 4 : ℝ) ≤ 4 := by
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_L hx)
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans ?_
  rw [Real.rpow_one, L]
  exact (Real.log_le_sub_one_of_pos (by positivity : 0 < exp 1 + x)).trans
    (by linarith [exp_one_lt_three])

private theorem bracket_log_error {m : ℝ} (hm : 1 ≤ m) :
    L (R m) ^ (1 / 4 : ℝ) - log m ^ (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 4 := by
  have hp := zero_lt_one.trans_le hm
  have h : L (R m) ≤ log m + L 2 := by
    unfold L
    rw [← Real.log_mul hp.ne' (by positivity)]
    apply Real.log_le_log (add_pos (exp_pos _) (R_pos _))
    have hb : R m ≤ 2 * m := by nlinarith [R_sq m]
    nlinarith [le_mul_of_one_le_left (exp_pos 1).le hm]
  have he := (le_R m).trans (le_add_of_nonneg_left (exp_pos 1).le)
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow (Real.log_nonneg hm)
    (Real.log_le_log hp he) (by norm_num)), ?_⟩
  have h' := (Real.rpow_le_rpow (L_pos (R_pos _).le).le h (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
    (Real.rpow_add_le_add_rpow (Real.log_nonneg hm) (L_pos (by norm_num : (0 : ℝ) ≤ 2)).le
      (by norm_num) (by norm_num))
  linarith [quarter_le_four (by norm_num : (0 : ℝ) ≤ 2) le_rfl]

/-- Bounded-remainder version of the leading trace asymptotic in §4.3. -/
theorem radialTrace_remainder {s : ℝ} (hs : 0 < s) (hm : 1 ≤ M s) :
    |radialTrace s - 4 * log (M s) ^ (1 / 4 : ℝ)| ≤ 100 := by
  have hc := trace_cutoff_error hs hm
  rw [trace_cutoff_substitution (M_pos s).le, abs_le] at hc
  have he := trace_primitive_error (one_le_R (M s))
  have hb := bracket_log_error hm
  have hp := Real.rpow_nonneg (L_pos (by norm_num : (0 : ℝ) ≤ 1)).le (1 / 4)
  have hh := quarter_le_four (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  exact abs_le.mpr ⟨by linarith [hc.1, he.1, hb.1],
    by linarith [hc.2, he.2, hb.2, exp_one_lt_three]⟩

/-- The diffusion trace differs from the leading logarithmic term by a
bounded amount. The nonlinear contribution is proportional to ε. -/
theorem diffusion_trace_remainder {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hm : 1 ≤ M (1 - t)) :
    |(diffusion (1 - t) (g t) 0).trace - 32 * π * traceScale t| ≤
      16 * π * (50 + 3 * C 0 * ε) := by
  have hp := hg.pos
  have he := trace_error hp (mul_nonneg (by norm_num) (hg.const_pos 0).le)
    hg.profile ht (finiteCollision_origin hg ht)
  rw [physical_collisionMatrix, smul_zero, add_zero, Matrix.trace_smul, smul_eq_mul, ← mul_sub,
    abs_mul, abs_of_pos hp] at he
  have he' : |(diffusion (1 - t) (g t) 0).trace - 8 * π * radialTrace (1 - t)| ≤
      16 * π * (3 * C 0) * ε := (mul_le_mul_iff_right₀ hp).mp (he.trans_eq (by ring))
  have hl := mul_le_mul_of_nonneg_left (radialTrace_remainder (sub_pos.mpr ht.2) hm)
    (by positivity : 0 ≤ 8 * π)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 8 * π), ← abs_mul] at hl
  rw [abs_of_nonneg (by positivity : 0 ≤ 8 * π)] at hl
  refine (abs_sub_le _ (8 * π * radialTrace (1 - t)) _).trans ?_
  unfold traceScale
  rw [show 8 * π * radialTrace (1 - t) - 32 * π * log (M (1 - t)) ^ (1 / 4 : ℝ) =
    8 * π * (radialTrace (1 - t) - 4 * log (M (1 - t)) ^ (1 / 4 : ℝ)) by ring]
  exact (add_le_add he' hl).trans_eq (by ring)

end Landau.Singularity
