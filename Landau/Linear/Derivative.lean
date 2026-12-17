module

public import Landau.Linear.Compactness
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Identifying the spatial derivative of the limit

For §3.1 (`eq:delay`), the lifted compactness argument yields limits of
the derivatives. A Taylor remainder quadratic in the spatial displacement,
with a coefficient uniform in the mesh size, identifies the limiting
linear map with the Fréchet derivative of the limiting function. In
particular the lifts commute with passage to the limit.
-/

@[expose] public section

noncomputable section
open Set Metric Filter Topology NormedSpace
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local quadratic remainder implies Fréchet differentiability. -/
theorem hasFDerivAt_of_quadratic {u : E → ℝ} {x : E} {A : E →L[ℝ] ℝ}
    {C : ℝ} (hC : 0 < C)
    (h : ∀ v, ‖v‖ ≤ 1 → |u (x + v) - u x - A v| ≤ C * ‖v‖ ^ 2) :
    HasFDerivAt u A x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : E) (show 0 < min 1 (ε / C) by positivity)] with v hv
  rw [mem_ball, dist_zero_right, lt_min_iff] at hv
  rw [Real.norm_eq_abs]
  refine (h v hv.1.le).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((lt_div_iff₀' hC).mp hv.2).le (norm_nonneg _)

private theorem quadratic_of_second {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E)
    {C : ℝ} (hC : 0 < C)
    (h : ∀ y ∈ closedBall x 1, ∀ v ∈ closedBall (0 : E) 1, |second u y v| ≤ C)
    (v : E) (hv : ‖v‖ ≤ 1) :
    |u (x + v) - u x - fderiv ℝ u x v| ≤ C * ‖v‖ ^ 2 := by
  have hv' : ‖normalize v‖ ≤ 1 := by
    by_cases hz : v = 0
    · simp [hz]
    · exact (norm_normalize hz).le
  have hb (s : ℝ) (hs : |s| ≤ ‖v‖) :
      |second u (x + s • normalize v) (normalize v) - 0| ≤ C := by
    rw [sub_zero]
    refine h _ ?_ _ ?_
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv').trans (hs.trans hv)
    · rwa [mem_closedBall, dist_zero_right]
  have hi := taylor_line hu x (normalize v) (norm_nonneg v) hC.le hb
    (s := ‖v‖) (abs_of_nonneg (norm_nonneg v)).le
  have he : fderiv ℝ u x (normalize v) * ‖v‖ = fderiv ℝ u x v := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, norm_smul_normalize]
  simpa only [he, norm_smul_normalize, zero_div, zero_mul, sub_zero] using hi

namespace Controlled

variable [FiniteDimensional ℝ E]
variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b t : ℝ}

/-- The first derivatives of the discrete approximations converge to
the actual derivative of the limit in operator norm. -/
theorem derivative_limit (c : Controlled a b V F) (ht : t ∈ Icc a b) (x : E) :
    DifferentiableAt ℝ (evolution V F a t) x ∧
      Tendsto (fun r => fderiv ℝ (sample V F a r t) x) mesh
        (𝓝 (fderiv ℝ (evolution V F a t) x)) := by
  let g (r : ℝ) := fderiv ℝ (sample V F a r t) x
  obtain ⟨B, _, hb⟩ := c.compact_fderiv (isCompact_singleton (x := x))
  have hB : ∀ᶠ r in mesh, ‖g r‖ ≤ B := by
    filter_upwards [mesh_small] with r hr using hb _ hr _ (gridTime_mem hr.1 ht).2 x rfl
  have hg := mesh_compact hB
  obtain ⟨C, hC, hc⟩ :=
    c.compact_second (isCompact_closedBall x 1) (isCompact_closedBall 0 1)
  have hd : HasFDerivAt (evolution V F a t) (limUnder mesh g) x := by
    refine hasFDerivAt_of_quadratic hC fun v hv => ?_
    have he : Tendsto (fun r => g r v) mesh (𝓝 (limUnder mesh g v)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hg
    apply le_of_tendsto (((c.tendsto_sample ht (x + v)).sub
      (c.tendsto_sample ht x)).sub he).abs
    filter_upwards [mesh_small] with r hr
    have h₁ := (gridTime_mem hr.1 ht).2
    exact quadratic_of_second (c.euler_smooth _ _ h₁) x hC (hc _ hr _ h₁) v hv
  exact ⟨hd.differentiableAt, hd.fderiv.symm ▸ hg⟩

/-- Spatial differentiability of the candidate on every time slice. -/
theorem evolution_differentiable (c : Controlled a b V F) (ht : t ∈ Icc a b) :
    Differentiable ℝ (evolution V F a t) := fun x => (c.derivative_limit ht x).1

/-- The tangent lift of the limit is the limit of the lifted schemes. -/
theorem evolution_lift (c : Controlled a b V F) (ht : t ∈ Icc a b) :
    slope (evolution V F a t) =
      evolution (fun i => liftField (V i)) (liftSource F) a t := by
  funext z
  have hd := (c.derivative_limit ht z.1).2
  have he : Tendsto (fun r => slope (sample V F a r t) z) mesh
      (𝓝 (slope (evolution V F a t) z)) :=
    ((ContinuousLinearMap.apply ℝ ℝ z.2).continuous.tendsto _).comp hd
  refine tendsto_nhds_unique he ((c.lift.tendsto_sample ht z).congr' ?_)
  filter_upwards [mesh_small] with r hr
  exact congrFun (c.sample_lift hr.1 ht).symm z

end Controlled
end Landau.Linear
