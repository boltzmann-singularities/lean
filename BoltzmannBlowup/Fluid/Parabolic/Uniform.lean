module

public import BoltzmannBlowup.Fluid.Parabolic.Scale
public import BoltzmannBlowup.Fluid.Hydro.Space

/-!
# Uniform convergence of the comparison fields on the whole space

For the limit on compact time intervals in `sec:conclude`, a bound on
compact sets in space does not suffice. A common spatial Lipschitz
constant and a common L² envelope give uniform decay at spatial infinity.
Both follow from the regularity of the component fields in `eq:NS`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace BoltzmannBlowup.Fluid.Parabolic

variable {T s η : ℝ} {u : Field} {p : ℝ → Vel → ℝ}

private theorem lipschitz (h : HydroSolution s u p) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 s, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖ := by
  choose C hc hC using fun (i j : Fin 3) => (h.velocity i).bounds [j]
  have hn : 0 ≤ ∑ j, ∑ i, C i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _
  refine ⟨(∑ j, ∑ i, C i j) + 1, by positivity, fun t ht x y => ?_⟩
  have hd := (h.smooth ht).differentiable (by simp)
  refine (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  refine (norm_le_sum_axis _).trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  refine Finset.sum_le_sum fun j _ => (norm_le_axis_sum _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  change |spatialDerivative j (u t) z i| ≤ C i j
  rw [component_spatialDerivative hd]
  exact (hC i j t ht).1 z

private theorem square_envelope (hs : 0 ≤ s) (h : HydroSolution s u p) :
    ∃ g : Vel → ℝ, Integrable (fun x => g x ^ 2) ∧
      ∀ t ∈ Icc 0 s, ∀ x, ‖u t x‖ ≤ g x := by
  choose g hg hG using fun i => (h.velocity i).envelope hs []
  refine ⟨_, (memLp_finsetSum Finset.univ (fun i _ => hg i)).integrable_sq, ?_⟩
  exact fun t ht x => (norm_le_axis_sum _).trans
    (Finset.sum_le_sum fun i _ => hG i t ht x)

private theorem small_tail {g : Vel → ℝ} (hg : Integrable (fun x => g x ^ 2)) :
    Tendsto (fun R : ℝ => ∫ x in (ball (0 : Vel) R)ᶜ, g x ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => ∫ x, (ball (0 : Vel) R)ᶜ.indicator (fun y => g y ^ 2) x)
      atTop (𝓝 (∫ _ : Vel, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => g y ^ 2)
      (.of_forall fun _ => (hg.indicator measurableSet_ball.compl).aestronglyMeasurable)
      _ hg
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      simp [mem_ball, hR]
    · refine .of_forall fun _ => .of_forall fun x => ?_
      exact (norm_indicator_le_norm_self (fun y => g y ^ 2) x).trans
        (Real.norm_of_nonneg (sq_nonneg _)).le
  simpa only [integral_zero, integral_indicator measurableSet_ball.compl] using h

/-- Uniform spatial decay on a compact slab, from the fluid regularity alone. -/
theorem decay (hs : 0 ≤ s) (h : HydroSolution s u p) (hη : 0 < η) :
    ∃ R > (0 : ℝ), ∀ t ∈ Icc 0 s, ∀ x, R ≤ ‖x‖ → ‖u t x‖ ≤ η := by
  obtain ⟨L, hL, hlip⟩ := lipschitz h
  obtain ⟨g, hg, hG⟩ := square_envelope hs h
  let r := η / 2 / L
  have hr : 0 < r := by unfold r; positivity
  have hvol : 0 < volume.real (ball (0 : Vel) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hc := mul_pos hvol (pow_pos (half_pos hη) 2)
  obtain ⟨R, hR, hsmall⟩ :=
    ((eventually_gt_atTop 0).and ((small_tail hg).eventually (gt_mem_nhds hc))).exists
  refine ⟨R + r, by positivity, fun t ht x hx => ?_⟩
  by_contra! hlarge
  have hsub : ball x r ⊆ (ball (0 : Vel) R)ᶜ := by
    intro y hy
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    rw [mem_compl_iff, mem_ball, dist_zero_right]
    linarith [norm_le_norm_sub_add x y]
  have hlow (y) (hy : y ∈ ball x r) : (η / 2) ^ 2 ≤ g y ^ 2 := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have he : L * r = η / 2 := by unfold r; field_simp
    have hh := (hlip t ht x y).trans (mul_le_mul_of_nonneg_left hy.le hL.le)
    exact pow_le_pow_left₀ (half_pos hη).le (by
      linarith [norm_le_norm_sub_add (u t x) (u t y), hG t ht y]) _
  have hi := (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hg.integrableOn measurableSet_ball hlow).trans (integral_mono_measure
      (Measure.restrict_mono hsub le_rfl) (.of_forall fun y => sq_nonneg (g y)) hg.integrableOn)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def,
    Measure.addHaar_ball_center volume x r] at hi
  exact (not_lt.mpr hi) hsmall

private theorem scaled_time {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc 0 s) :
    a * a * t ∈ Icc 0 s :=
  ⟨mul_nonneg (mul_nonneg ha.1 ha.1) ht.1,
    (mul_le_of_le_one_left ht.1 ((mul_le_of_le_one_left ha.1 ha.2).trans ha.2)).trans ht.2⟩

private theorem compact_uniform (h : HydroSolution s u p) (R : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 s, ∀ x ∈ closedBall (0 : Vel) R,
      ‖rescaled u n t x - u t x‖ ≤ η := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc 0 s ×ˢ closedBall (0 : Vel) R
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hc : ContinuousOn (fun z : ℝ × ℝ × Vel => changeVelocity z.1 z.1 u z.2.1 z.2.2) K := by
    refine continuous_fst.continuousOn.smul (h.continuous.comp
      (f := fun z : ℝ × ℝ × Vel => (z.1 * z.1 * z.2.1, z.1 • z.2.2)) (by fun_prop) ?_)
    exact fun z hz => ⟨scaled_time hz.1 hz.2.1, trivial⟩
  obtain ⟨δ, hδ, hd⟩ := uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) η hη
  filter_upwards [b_limit.eventually (ball_mem_nhds _ hδ)] with n hn t ht x hx
  have hdist : dist (b n, t, x) (1, t, x) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.mp hn) ((dist_self _).trans_lt hδ)
  have hd' := hd (b n, t, x) ⟨⟨(b_pos n).le, (b_lt_one n).le⟩, ht, hx⟩
    (1, t, x) ⟨⟨zero_le_one, le_rfl⟩, ht, hx⟩ hdist
  simpa only [dist_eq_norm, rescaled, changeVelocity, one_smul, one_mul] using hd'.le

/-- Whole-space uniform convergence on every time interval ending before the focus. -/
theorem uniform (hT : 0 < T) (h : NS T u) {s η : ℝ} (hs : s < T) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 s, ∀ x, ‖rescaled u n t x - u t x‖ ≤ η := by
  obtain ⟨s', hs', p, h'⟩ := h.slab (show max 0 s ∈ Ico 0 T from
    ⟨le_max_left _ _, max_lt hT hs⟩)
  have hs'₀ := (le_max_left _ _).trans hs'.1.le
  have hs'₁ := (le_max_right _ _).trans hs'.1.le
  obtain ⟨R, hR, hsmall⟩ := decay hs'₀ h' (half_pos hη)
  filter_upwards [compact_uniform h' (2 * R) hη] with n hn t ht x
  have ht' := Icc_subset_Icc_right hs'₁ ht
  by_cases hx : x ∈ closedBall (0 : Vel) (2 * R)
  · exact hn t ht' x hx
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  have hxb : R ≤ ‖b n • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (b_pos n).le]
    linarith [mul_le_mul_of_nonneg_right (half_le_b n) (norm_nonneg x)]
  have hb := scaled_time (show b n ∈ Icc (0 : ℝ) 1 from ⟨(b_pos n).le, (b_lt_one n).le⟩) ht'
  refine (norm_sub_le _ _).trans ?_
  rw [rescaled, changeVelocity, norm_smul, Real.norm_of_nonneg (b_pos n).le]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (b_lt_one n).le).trans
    (hsmall _ hb _ hxb)) (hsmall t ht' x (by linarith))).trans (by linarith)

end BoltzmannBlowup.Fluid.Parabolic
