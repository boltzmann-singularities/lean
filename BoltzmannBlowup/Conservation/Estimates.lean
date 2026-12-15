module

public import BoltzmannBlowup.Conservation.Line
public import BoltzmannBlowup.Mild.Map

/-!
# Quantitative estimates of the construction and conservation argument

In §2.3, `mildMap_quadratic_image` and `mildMap_weighted_lipschitz`
give the coefficients of the bounds for (2.5), `eq:map`, before the
smallness assumption is imposed. `moment_collision_nonnegative` states
the moment identity for arbitrary nonnegative Borel data using extended
integrals. `entropy_negative_part` gives the pointwise entropy bound at
the end of the subsection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace BoltzmannBlowup

/-- The image radius in (2.5) is bounded by the amplitude plus a
quadratic error, with an explicit coefficient valid for all kernels. -/
theorem mildMap_quadratic_image (k : Kernel) {d : ℝ} (hd : 0 < d) {f : Gas}
    (hf : GasBall k (2 * d) f) :
    GasBall k (d + 4 * SmallData.lineConstant * d ^ 2) (mildMap k d f) := by
  refine ⟨mildMap_measurable k d hf.1, fun t x v => ?_⟩
  unfold mildMap
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    have hfree : 0 < free k d t x v := datum_pos hd k _ _
    refine ⟨add_nonneg (mul_nonneg (attenuation_pos _ _ _ _ _ _).le hfree.le)
      (hf.integratedGain_nonneg _ _ _), ?_⟩
    have ha := (mul_le_of_le_one_left hfree.le (hf.attenuation_le_global (t := t) le_rfl x v)).trans
      (free_le_envelope k hd.le t x v)
    exact (add_le_add ha (hf.integratedGain_bound_global x v)).trans_eq (by ring)
  · rw [ite_eq_right ht]
    exact ⟨le_rfl, mul_nonneg (by unfold SmallData.lineConstant; positivity)
      (envelope_pos _ _ _ _).le⟩

/-- The Lipschitz coefficient for (2.5), retaining its linear and
quadratic dependence on the amplitude. -/
theorem mildMap_weighted_lipschitz (k : Kernel) {d D : ℝ} (hd : 0 < d)
    {f g : Gas} (hf : GasBall k (2 * d) f) (hg : GasBall k (2 * d) g)
    (hD : 0 ≤ D) (hgap : GasGap k D f g) :
    GasGap k ((5 * SmallData.lineConstant * d + 4 * SmallData.lineConstant ^ 2 * d ^ 2) * D)
      (mildMap k d f) (mildMap k d g) := by
  intro t x v
  unfold mildMap
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, add_sub_add_comm, ← sub_mul]
    refine (abs_add_le _ _).trans ?_
    have hfree : 0 < free k d t x v := datum_pos hd k _ _
    rw [abs_mul, abs_of_pos hfree]
    have hl := attenuation_lipschitz_on t k hf.1 hg.1 (fun s _ => hf.nonneg s)
      (fun s _ => hg.nonneg s) (hf.bound_on t) (hg.bound_on t) (fun s _ => hgap s)
      hD (u := 0) le_rfl le_rfl x v
    have h := mul_le_mul hl (free_le_envelope k hd.le t x v) hfree.le
      ((abs_nonneg _).trans hl)
    exact (add_le_add h (hf.integratedGain_diff_global hg hD hgap x v)).trans_eq (by ring)
  · rw [ite_eq_right ht, ite_eq_right ht, sub_zero, abs_zero]
    exact mul_nonneg (by unfold SmallData.lineConstant; positivity) (envelope_pos _ _ _ _).le

/-- Equality of the `P_t` moments of gain and loss for any nonnegative
Borel velocity density. Both integrals are allowed to be infinite. -/
theorem moment_collision_nonnegative (k : Kernel) (t : ℝ) (x : Vel)
    {h : Vel → ℝ} (hm : Measurable h) (hn : ∀ v, 0 ≤ h v) :
    (∫⁻ v, ENNReal.ofReal (momentWeight t x v) *
      ∫⁻ w, ∫⁻ σ : sphere (0 : Vel) 1, ENNReal.ofReal (‖v - w‖ ^ k.γ *
        (h (postV v w σ.val) * h (postW v w σ.val))) ∂scattering) =
    ∫⁻ v, ENNReal.ofReal (momentWeight t x v * h v) *
      ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ k.γ * h w) := by
  let P := fun p : Vel × Vel => ENNReal.ofReal (‖p.1 - p.2‖ ^ k.γ * (h p.1 * h p.2))
  have hp : Measurable P :=
    ((show Measurable (fun p : Vel × Vel => ‖p.1 - p.2‖ ^ k.γ) by fun_prop).mul
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd))).ennreal_ofReal
  have hs (v w : Vel) : P (w,v) = P (v,w) := by
    simp only [P, norm_sub_rev w v, mul_comm (h w) (h v)]
  have hw : Measurable (momentWeight t x) := by unfold momentWeight bracket; fun_prop
  have hb := collision_invariant_lintegral hw (momentWeight_transport.nonneg t x)
    (moment_invariant t x) hp hs
  refine Eq.trans ?_ (hb.trans ?_)
  · refine lintegral_congr fun v => congrArg (ENNReal.ofReal (momentWeight t x v) * ·)
      (lintegral_congr fun w => lintegral_congr fun σ => ?_)
    have hu : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
    simp only [P, collision_relative, norm_smul, hu, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  · refine lintegral_congr fun v => ?_
    rw [ENNReal.ofReal_mul (momentWeight_transport.nonneg _ _ _), mul_assoc]
    refine congrArg (ENNReal.ofReal (momentWeight t x v) * ·) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    simp only [P, mul_left_comm (‖v - w‖ ^ k.γ) (h v), ENNReal.ofReal_mul (hn v)]

/-- The exact pointwise bound on the negative entropy in §2.3. The
application uses `A = ‖x‖² + ‖v‖²`. -/
theorem entropy_negative_part {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    max (-(r * Real.log r)) 0 ≤ A * r + Real.exp (-1 - A) := by
  refine max_le ?_ (add_nonneg (mul_nonneg hA hr) (Real.exp_pos _).le)
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_mul, neg_zero, mul_zero, zero_add]
    exact (Real.exp_pos _).le
  have he := Real.exp_pos (-1 - A)
  have hl := Real.log_le_sub_one_of_pos (div_pos he h)
  rw [Real.log_div he.ne' h.ne', Real.log_exp] at hl
  have hz := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul (Real.exp (-1 - A) / r), div_mul_cancel₀ _ h.ne'] at hz
  linarith only [hz]

end BoltzmannBlowup
