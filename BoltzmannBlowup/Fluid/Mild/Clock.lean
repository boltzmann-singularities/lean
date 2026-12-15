module

public import BoltzmannBlowup.Fluid.Mild.Primitive

/-!
# Exponential weight for the characteristic iteration

Section 5, `sec:perturbation`. We implement Gronwall's estimate and
the iteration on the whole slab at once. The weight `clock` is the
exponential of the integrable time majorant, so `clock_estimate`
gives the contraction factor one half, including across the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Continuity of the primitive on the slab, with closed-interval integrals. -/
theorem primitive_continuous {U : ℝ} {f : ℝ → ℝ}
    (hU : 0 ≤ U) (hf : IntegrableOn f (Icc 0 U)) :
    ContinuousOn (fun t => ∫ s in Icc 0 t, f s) (Icc 0 U) := by
  rw [← uIcc_of_le hU] at hf
  have h := intervalIntegral.continuousOn_primitive_interval hf
  rw [uIcc_of_le hU] at h
  refine h.congr fun t ht => ?_
  dsimp only
  rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]

/-- The time weight is continuous away from the single exceptional time. -/
theorem continuous_timeWeight (T U : ℝ) : ContinuousOn (timeWeight T) (regularTimes T U) := by
  exact ContinuousOn.rpow_const (show ContinuousOn (timeScale T) (regularTimes T U)
    by unfold timeScale; fun_prop) (fun _ hs => Or.inl (timeScale_pos hs.2).ne')

/-- Exponential time weight for the global contraction. -/
def clock (T K t : ℝ) := Real.exp (K * ∫ s in Icc 0 t, timeWeight T s)

/-- Positivity for all times, with no restriction on the rate. -/
theorem clock_pos (T K t : ℝ) : 0 < clock T K t := Real.exp_pos _

/-- Normalisation at the start of the slab. -/
theorem clock_zero (T K : ℝ) : clock T K 0 = 1 := by
  simp [clock]

/-- The exponential weight dominates one for a nonnegative rate. -/
theorem clock_one {K : ℝ} (hK : 0 ≤ K) (T t : ℝ) : 1 ≤ clock T K t :=
  Real.one_le_exp_iff.mpr (mul_nonneg hK (integral_nonneg (timeWeight_nonneg T)))

/-- Monotonicity of the exponential weight on the whole interval. -/
theorem clock_mono {K t u : ℝ} (hK : 0 ≤ K) (T : ℝ) (h : t ≤ u) :
    clock T K t ≤ clock T K u := by
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left ?_ hK
  exact setIntegral_mono_set (integrableOn_timeWeight T 0 u)
    (ae_of_all _ (timeWeight_nonneg T)) (ae_of_all _ (Icc_subset_Icc le_rfl h))

/-- Joint continuity is not required of the coefficient at the focus.
Its primitive and hence its exponential remain continuous. -/
theorem clock_continuous {U : ℝ} (hU : 0 ≤ U) (T K : ℝ) :
    ContinuousOn (clock T K) (Icc 0 U) :=
  (continuousOn_const.mul (primitive_continuous hU (integrableOn_timeWeight T 0 U))).rexp

/-- Differential equation for the exponential weight at regular times. -/
theorem clock_deriv {T U t : ℝ} (ht : t ∈ regularTimes T U) (K : ℝ) :
    HasDerivWithinAt (clock T K) (K * timeWeight T t * clock T K t) (Icc 0 U) t := by
  rw [mul_comm]
  exact ((primitive_deriv (continuous_timeWeight T U) (integrableOn_timeWeight T 0 U) ht).const_mul
    K).exp

/-- Exact integration of the weighted time majorant. -/
theorem clock_integral {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (K : ℝ) :
    (∫ s in Icc 0 t, K * timeWeight T s * clock T K s) = clock T K t - 1 := by
  have hc := clock_continuous ht T K
  have hi : IntegrableOn (fun s => K * timeWeight T s * clock T K s) (Icc 0 t) :=
    IntegrableOn.mul_continuousOn ((integrableOn_timeWeight T 0 t).const_mul K) hc isCompact_Icc
  have h := recover_integral hT hc hi (fun _ hs => clock_deriv hs K) t ⟨ht, le_rfl⟩
  rw [clock_zero] at h
  linarith

/-- One integration of an estimate with coefficient C and exponential
rate 2C gains a factor of one half. -/
theorem clock_estimate {T t C A : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 t))
    (hb : ∀ s ∈ regularTimes T t,
      |f s| ≤ C * timeWeight T s * clock T (2 * C) s * A) :
    |∫ s in Icc 0 t, f s| ≤ A / 2 * clock T (2 * C) t := by
  let g := fun s => 2 * C * timeWeight T s * clock T (2 * C) s
  have hg : IntegrableOn g (Icc 0 t) :=
    IntegrableOn.mul_continuousOn ((integrableOn_timeWeight T 0 t).const_mul (2 * C))
      (clock_continuous ht _ _) isCompact_Icc
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t), |f s| ≤ A / 2 * g s := by
    filter_upwards [ae_regularTimes T t] with s hs
    exact (hb s hs).trans_eq (by unfold g; ring)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae hi.abs (hg.const_mul (A / 2)) hd).trans ?_)
  unfold g
  rw [integral_const_mul, clock_integral hT ht]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

end BoltzmannBlowup.Fluid.Mild
