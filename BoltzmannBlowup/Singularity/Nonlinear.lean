module

public import BoltzmannBlowup.Mild.Continuity

/-!
# Nonlinear pointwise loss of regularity

Theorem 1, `eq:sing` (1.3), and the density statement following Remark 2.
The fixed point from `eq:map` (2.5) satisfies the actual equation on the
stationary line. The lower barrier and Fatou's lemma yield the one-sided
frequency limit without an estimate of its logarithmic rate. We also
verify failure of integrability exactly on the limiting slice.

Main declarations `IsMildFixedPoint.density_bound`, `IsMildFixedPoint.density_atTop` and
`exists_mild_singularity`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- Velocity slices of the pointwise representative are Borel measurable. -/
theorem IsMildFixedPoint.slice_measurable (hf : IsMildFixedPoint k d f) (t : ℝ) (x : Vel) :
    Measurable (f t x) := by
  have h : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) := hf.1.1
  exact h.comp (show Measurable (fun w : Vel => (t,x,w)) by fun_prop)

/-- Global pointwise upper bound of Theorem 1. -/
theorem IsMildFixedPoint.le_profile (hf : IsMildFixedPoint k d f)
    (t : ℝ) (x v : Vel) : f t x v ≤ 2 * d * profile k v :=
  (hf.1.le _ _ _).trans
    (mul_le_mul_of_nonneg_left (envelope_le_profile _ _ _ _) hf.1.radius_nonneg)

/-- The classical equation on the stationary characteristic before focusing. -/
theorem IsMildFixedPoint.stationary (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => f s 0 0) (originGain k f t - f t 0 0 * frequency k f t) t := by
  simpa only [smul_zero, add_zero, gain_origin, loss_origin] using hf.hasDerivAt hd hs ht 0 0

/-- Both one-sided singularity limits in (1.3) hold for the same nonlinear
solution, without any additional analytic inputs. -/
theorem IsMildFixedPoint.breakdown (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) : PointwiseBreakdown k f := by
  refine breakdown_of_barriers k f hd
    (Real.exp_pos (-(SmallData.lineConstant * (2 * d)))) ?_
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1.le, by linarith only [ht.2]⟩
  refine ⟨hf.slice_measurable _ _, fun w => (hf.bounds ht' 0 w).1, ?_, hf.stationary hd hs ht⟩
  intro w
  simpa only [envelope, focusY, zero_add, mul_assoc] using hf.1.le t 0 w

/-- The power-weighted velocity slice fails to be integrable at the
focusing point itself. -/
theorem IsMildFixedPoint.nonintegrable_at_focus (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) : ¬ Integrable (fun w => speed k w * f 1 0 w) := by
  let c := Real.exp (-(SmallData.lineConstant * (2 * d)))
  have hc : 0 < c := Real.exp_pos _
  intro hi
  apply critical_tail k
  have hm : Measurable (fun w => speed k w * profile k w) := by
    unfold speed profile bracket
    fun_prop
  refine (hi.const_mul (c * d)⁻¹).mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have h : c * free k d 1 0 w ≤ f 1 0 w := (hf.bounds (by norm_num) 0 w).1
  rw [free_at_one] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (speed_nonneg k w) (profile_pos k w).le)]
  have he := mul_le_mul_of_nonneg_left h (speed_nonneg k w)
  have he' : c * d * (speed k w * profile k w) ≤ speed k w * f 1 0 w :=
    le_trans (le_of_eq (by ring)) he
  exact (le_of_eq (inv_mul_cancel_left₀ (mul_pos hc hd).ne' _).symm).trans
    (mul_le_mul_of_nonneg_left he' (by positivity))

/-- At positive γ the ordinary density remains bounded on the entire
extension, including the focusing time. -/
theorem IsMildFixedPoint.density_bound (hf : IsMildFixedPoint k d f)
    (hk : 0 < k.γ) (t : ℝ) (x : Vel) :
    Integrable (f t x) ∧ 0 ≤ density f t x ∧
      density f t x ≤ 2 * d * ∫ w : Vel, profile k w :=
  hard_density_bound k hk f (hf.slice_measurable t x) (hf.1.nonneg t x) (hf.le_profile t x)

/-- The density itself diverges at the origin in the constant-kernel case. -/
theorem IsMildFixedPoint.density_atTop (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hk : k.γ = 0) :
    Tendsto (fun t => density f t 0) (𝓝[<] 1) atTop := by
  have he : frequency k f = fun t => density f t 0 := by
    funext t
    simp only [frequency, speed, hk, Real.rpow_zero, one_mul, density]
  rw [← he]
  exact (hf.breakdown hd hs).1

/-- Unconditional nonlinear existence and pointwise loss of regularity for
all kernels at the same amplitude threshold. -/
theorem exists_mild_singularity (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    ∃ f, IsMildFixedPoint k d f ∧ PointwiseBreakdown k f := by
  obtain ⟨f,hf,-⟩ := exists_mildFixedPoint k hd hs
  exact ⟨f,hf,hf.breakdown hd hs⟩

end BoltzmannBlowup
