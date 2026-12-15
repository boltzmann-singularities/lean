module

public import BoltzmannBlowup.Fluid.Space.Limit

/-!
# Joint continuity of dilation

The action of positive dilations is continuous on the profile space in
`eq:profile`. We first construct an integrable majorant on compactly
supported fields and then use the density and scaling estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {α : Type*} {l : Filter α} {u : α → Vel → Vel} {f : Vel → Vel}
  {r : α → ℝ} {b : ℝ}

/-- Common pointwise bound on a compact interval of positive dilations. -/
theorem compact_dilation_bound {E : Type*} [NormedAddCommGroup E] {φ : Vel → E}
    (hφ : Continuous φ) (hk : HasCompactSupport φ) {p : ℝ≥0∞} (hb : 0 < b) :
    ∃ G : Vel → ℝ, MemLp G p volume ∧ ∀ c ≥ b, ∀ x, ‖φ (c • x)‖ ≤ G x := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hk.isCompact.isBounded
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hφ
  refine ⟨_, memLp_indicator_const p (s := Metric.closedBall (0:Vel) (R/b))
    measurableSet_closedBall.nullMeasurableSet C (.inr measure_closedBall_lt_top.ne), fun c hc x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall 0 (R / b)
  · rw [indicator_of_mem hx]
    exact hC _
  rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (f := φ) (x := c • x), norm_zero]
  intro h
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hb, mul_comm]
  have h' := hR _ h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hb.trans_le hc)] at h'
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans h'

private theorem rescale_compact_limit [l.IsCountablyGenerated]
    (hf : MemX f) (hk : HasCompactSupport f) (hr : Tendsto r l (𝓝 b)) (hb : 0 < b) :
    XLimit (fun a => Fluid.rescale (r a) f) l (Fluid.rescale b f) := by
  have hd := hf.1.continuous_fderiv (by simp)
  have hp := hr.eventually (lt_mem_nhds hb)
  refine xLimit_of_dominated (hf.rescale hb) (hp.mono fun _ ha => hf.rescale ha) ?_ ?_
  · intro i
    obtain ⟨G,hG,hG'⟩ := compact_dilation_bound hd (hk.fderiv ℝ) (p := 2) (half_pos hb)
    refine ⟨_, hG.const_mul ((b+1)^2), ?_⟩
    filter_upwards [hr.eventually (lt_mem_nhds (half_lt_self hb)),
      hr.eventually (gt_mem_nhds (lt_add_one b))] with a ha ha' x
    rw [spatialDerivative_rescale i hf.differentiable, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := (fderiv ℝ f (r a • x)).le_opNorm (axis i)
    rw [show ‖axis i‖ = 1 by simp [axis], mul_one] at hle
    have h₀ := (half_pos hb).trans ha
    exact mul_le_mul (pow_le_pow_left₀ h₀.le ha'.le 2) (hle.trans (hG' _ ha.le _))
      (norm_nonneg _) (sq_nonneg _)
  · intro i x
    simp only [spatialDerivative_rescale i hf.differentiable, Pi.smul_apply]
    have hc : Continuous (spatialDerivative i f) := hd.clm_apply continuous_const
    exact (hr.pow 2).smul ((hc.tendsto _).comp (hr.smul_const x))

/-- X convergence of the rescalings of a fixed smooth field. -/
theorem MemX.rescale_limit [l.IsCountablyGenerated] (hf : MemX f)
    (hr : Tendsto r l (𝓝 b)) (hb : 0 < b) :
    XLimit (fun a => Fluid.rescale (r a) f) l (Fluid.rescale b f) := by
  have hp := hr.eventually (lt_mem_nhds hb)
  refine ⟨hf.rescale hb, hp.mono fun _ ha => hf.rescale ha, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (3 * (Real.sqrt b + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg, hk, hd⟩ := exists_compact_X f hf δ hδ
  have h := (rescale_compact_limit hg hk hr hb).tendsto
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)), hp,
    hr.sqrt.eventually (gt_mem_nhds (lt_add_one _))] with a ha hpos hroot
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (xNorm_nonneg _)]
  have he := xNorm_triangle (hf.rescale hpos) (hg.rescale hpos) (hf.rescale hb)
  have he' := xNorm_triangle (hg.rescale hpos) (hg.rescale hb) (hf.rescale hb)
  refine lt_of_le_of_lt (he.trans (add_le_add_right he' _)) ?_
  rw [xNorm_sub_comm (Fluid.rescale (r a) f), ← rescale_sub, ← rescale_sub b,
    xNorm_rescale (hg.sub hf) hpos, xNorm_rescale (hg.sub hf) hb]
  have hmul : δ * (3 * (Real.sqrt b + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hmul, hδ, ha, mul_le_mul hroot.le hd (xNorm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg b)]

/-- Joint X convergence for changing fields and changing positive scales. -/
theorem XLimit.rescale [l.IsCountablyGenerated] (h : XLimit u l f) (hr : Tendsto r l (𝓝 b))
    (hb : 0 < b) : XLimit (fun a => Fluid.rescale (r a) (u a)) l (Fluid.rescale b f) := by
  have hp := hr.eventually (lt_mem_nhds hb)
  apply (h.target.rescale_limit hr hb).trans
  · filter_upwards [hp,h.mem] with a ha ha' using ha'.rescale ha
  have ht := hr.sqrt.mul h.tendsto
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hp,h.mem] with a ha ha'
  rw [← rescale_sub, xNorm_rescale (ha'.sub h.target) ha]

end BoltzmannBlowup.Fluid
