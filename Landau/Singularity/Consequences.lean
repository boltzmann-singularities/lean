module

public import Landau.Singularity.TimeLaw

/-!
# Non-extension and failure of twice differentiability

Consequences following Theorem 1. At the temporal endpoint the mean
value theorem rules out even differentiability of an extension restricted
to the single ray (x,v)=(0,0). The spatial cusp likewise rules out
differentiability of the spatial differential of the trace at zero.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Landau

namespace Singularity

/-- A derivative tending to negative infinity on a left neighbourhood
precludes a finite derivative at the endpoint. -/
theorem not_differentiable_of_deriv_atBot {F : ℝ → ℝ} {b : ℝ}
    (h : Tendsto (deriv F) (𝓝[<] b) atBot) : ¬ DifferentiableAt ℝ F b := by
  intro hd
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1
  let M := min (deriv F b - 1) 0
  have hm : M < deriv F b := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨a, ha, hF⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (h.eventually (eventually_lt_atBot M))
  obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ x in 𝓝[<] b, x ∈ Ioo a b from Ioo_mem_nhdsLT ha).and
    (hs.eventually (lt_mem_nhds hm))).exists
  have hdiff (y : ℝ) (hy : y ∈ Ico x b) : DifferentiableAt ℝ F y := by
    have hy' : deriv F y < M := hF ⟨hx.1.trans_le hy.1, hy.2⟩
    exact differentiableAt_of_deriv_ne_zero (hy'.trans_le (min_le_right _ _)).ne
  have hc : ContinuousOn F (Icc x b) := by
    intro y hy
    rcases hy.2.eq_or_lt with h' | h'
    · exact h'.symm ▸ hd.continuousAt.continuousWithinAt
    exact (hdiff y ⟨hy.1, h'⟩).continuousAt.continuousWithinAt
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope' F hx.2 hc
    (fun y hy => (hdiff y ⟨hy.1.le, hy.2⟩).differentiableWithinAt)
  have hy' : deriv F y < M := hF ⟨hx.1.trans hy.1, hy.2⟩
  rw [he, slope_comm] at hy'
  exact (not_lt.mpr hy'.le) hx'

/-- The scale used for normalizing the spatial gradient tends to zero. -/
theorem tendsto_cuspScale :
    Tendsto (fun h : ℝ => h * √(log (1 / h))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_Lambda_pow_mul_rpow 1 zero_lt_one
  simp only [pow_one, rpow_one] at h
  refine tendsto_zero_of_abs_le h ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hl : 0 ≤ log (1 / r) := log_nonneg (one_le_div hr.1 |>.mpr hr.2.le)
  have he : Lambda r = 1 + log (1 / r) := by
    rw [Lambda, log_div (exp_pos 1).ne' hr.1.ne', log_exp,
      log_div one_ne_zero hr.1.ne', log_one]
    ring
  rw [abs_of_nonneg (mul_nonneg hr.1.le (sqrt_nonneg _)), he, mul_comm r]
  exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) hr.1.le

/-- A nonzero cusp coefficient forces the slope at zero to diverge,
which contradicts differentiability. -/
theorem not_differentiable_of_cusp {F : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (h : Tendsto (fun r : ℝ => F r / (r * √(log (1 / r)))) (𝓝[>] 0) (𝓝 K)) :
    ¬ DifferentiableAt ℝ F 0 := by
  intro hd
  have hs := tendsto_sqrt_atTop.comp tendsto_log_inv
  have h₁ : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h' := h.mul tendsto_cuspScale
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hs.eventually_gt_atTop 0] with r hr hp
    exact div_mul_cancel₀ _ (mul_pos (show 0 < r from hr) hp).ne'
  have hzero := tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h₁
  have h₂ := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  rw [slope_fun_def_field] at h₂
  simp only [hzero, sub_zero] at h₂
  have h₃ : Tendsto (fun r : ℝ => F r / r) (𝓝[>] 0) atTop := by
    refine (h.pos_mul_atTop hk hs).congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with r hr
    change F r / (r * √(log (1 / r))) * √(log (1 / r)) = _
    change 0 < √(log (1 / r)) at hr
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hr.ne']
  obtain ⟨r, hr, hr'⟩ := ((h₂.eventually (gt_mem_nhds (lt_add_one (deriv F 0)))).and
    (h₃.eventually_gt_atTop (deriv F 0 + 1))).exists
  exact (not_lt.mpr hr'.le) hr

end Singularity

namespace FocusingLaws

open Singularity

variable {ε κ : ℝ} {f : Gas} {trace : Phase → ℝ}

/-- No continuation agreeing at the origin near time one can have a
finite time derivative there. -/
theorem no_time_extension (h : FocusingLaws ε κ f trace) (hε : 0 < ε) (hκ : 0 < κ)
    {F : ℝ → ℝ} (he : F =ᶠ[𝓝[<] 1] (fun r => f r 0 0)) :
    ¬ DifferentiableAt ℝ F 1 := by
  refine not_differentiable_of_deriv_atBot
    ((time_tendsto_atBot hε hκ h.time).congr' ?_)
  obtain ⟨a, ha, hF⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have heq : F =ᶠ[𝓝 t] (fun r => f r 0 0) := mem_of_superset (isOpen_Ioo.mem_nhds ht) hF
  exact heq.deriv_eq.symm

/-- In particular there is no differentiable extension in spacetime. -/
theorem no_extension (h : FocusingLaws ε κ f trace) (hε : 0 < ε) (hκ : 0 < κ)
    {F : ℝ × Phase → ℝ} (he : ∀ᶠ r in 𝓝[<] (1 : ℝ), F (r, 0) = f r 0 0) :
    ¬ DifferentiableAt ℝ F (1, 0) := by
  intro hd
  exact h.no_time_extension hε hκ (F := fun r => F (r, 0)) he
    (hd.comp 1 (show DifferentiableAt ℝ (fun r : ℝ => (r, (0 : Phase))) 1 by fun_prop))

/-- Failure of twice differentiability of the trace in the spatial variable. -/
theorem trace_not_twice_differentiable (h : FocusingLaws ε κ f trace) (hε : 0 < ε)
    (hκ : 0 < κ) :
    ¬ DifferentiableAt ℝ (fderiv ℝ (fun x : Vel => trace (x, 0))) 0 := by
  intro hd
  let e := basisVec 0
  have hk : 0 < 4 * k₀ * κ * ε ^ 2 := by unfold k₀; positivity
  have H := not_differentiable_of_cusp hk
    (F := fun r => fderiv ℝ (fun x => trace (x, 0)) (r • e) e)
    (h.cusp e (norm_basisVec _))
  have hd' : DifferentiableAt ℝ (fderiv ℝ (fun x : Vel => trace (x, 0))) ((0 : ℝ) • e) := by
    rwa [zero_smul]
  exact H ((hd'.comp 0 (show DifferentiableAt ℝ (fun r : ℝ => r • e) 0 by fun_prop)).clm_apply
    (differentiableAt_const _))

end FocusingLaws
end Landau
