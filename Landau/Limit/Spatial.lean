module

public import Landau.Limit.Extraction

/-!
# Spatial regularity and convergence of the delayed slices

For §3.3, the limit of the order-(k+1) tensors is the derivative of
the order-k limit. Uniform convergence is local in phase space and
extends to the initial time. Since the delay vanishes, all spatial
derivatives of the delayed input converge to the same limits.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Landau.Limit.Convergent

variable {ε T t : ℝ} {C : ℕ → ℝ} (X : Convergent ε C)

/-- The candidate moving solution, obtained by evaluating the zeroth tensor. -/
def solution (t : ℝ) (q : Phase) : ℝ :=
  continuousMultilinearCurryFin0 ℝ Phase ℝ (X.z 0 (t, q))

/-- Convergence at a fixed spacetime point. -/
theorem tendsto_z (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) (q : Phase) :
    Tendsto (fun r => iteratedFDeriv ℝ k (X.f r t) q) atTop (𝓝 (X.z k (t, q))) :=
  (X.conv k t ‖q‖ ht.2).tendsto_at (x := (t, q)) ⟨⟨ht.1, le_rfl⟩, by simp⟩

/-- The limit tensors form the derivatives of one spatial function. -/
theorem hasFDerivAt_z (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) (q : Phase) :
    HasFDerivAt (fun y => X.z k (t, y))
      (continuousMultilinearCurryLeftEquiv ℝ (n := k) (fun _ => Phase) ℝ (X.z (k+1) (t, q))) q := by
  let A := continuousMultilinearCurryLeftEquiv ℝ (n := k) (fun _ => Phase) ℝ
  apply hasFDerivAt_of_tendstoUniformlyOnFilter
    (l := atTop) (f := fun r => iteratedFDeriv ℝ k (X.f r t))
    (f' := fun r y => A (iteratedFDeriv ℝ (k+1) (X.f r t) y))
    (g' := fun y => A (X.z (k+1) (t, y)))
  · rw [tendstoUniformlyOnFilter_iff]
    intro δ hδ
    have h := tendstoUniformlyOn_iff.mp (X.conv (k+1) t (‖q‖ + 1) ht.2) δ hδ
    have hb : ∀ᶠ y in 𝓝 q, y ∈ closedBall (0 : Phase) (‖q‖ + 1) :=
      mem_of_superset (isOpen_ball.mem_nhds (show q ∈ ball (0 : Phase) (‖q‖ + 1) by simp))
        ball_subset_closedBall
    filter_upwards [h.prod_mk hb] with p hp
    rw [A.isometry.dist_eq]
    exact hp.1 (t, p.2) ⟨⟨ht.1, le_rfl⟩, hp.2⟩
  · filter_upwards [(X.covers ht.2).prod_inl (𝓝 q)] with p hp
    have hd := ((X.valid p.1).smooth.smooth _ ⟨ht.1, hp⟩).differentiable_iteratedFDeriv
      (m := k) (mod_cast ENat.natCast_lt_top k) p.2
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    change HasFDerivAt _ (A (A.symm _)) _
    rw [A.apply_symm_apply]
    exact hd.hasFDerivAt
  · exact .of_forall (X.tendsto_z ht k)

/-- Identification of every limiting spatial tensor. -/
theorem jet_eq (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    iteratedFDeriv ℝ k (X.solution t) = fun q => X.z k (t, q) := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    funext q
    exact LinearIsometryEquiv.symm_apply_apply _ _
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext q
    rw [Function.comp_apply, (X.hasFDerivAt_z ht k q).fderiv]
    exact LinearIsometryEquiv.symm_apply_apply _ _

/-- All spatial slices are smooth. -/
theorem smooth (ht : t ∈ Ico (0 : ℝ) 1) : ContDiff ℝ ∞ (X.solution t) := by
  have hd (k : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ k (X.solution t)) := by
    rw [X.jet_eq ht]
    exact fun q => (X.hasFDerivAt_z ht k q).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun k _ => (hd k).continuous, fun k _ => hd k⟩

/-- Joint continuity of every spatial derivative on compact time slabs. -/
theorem joint (hT : T < 1) : Linear.SpatiallySmooth 0 T X.solution := by
  have ht {t : ℝ} (h : t ∈ Icc (0 : ℝ) T) : t ∈ Ico (0 : ℝ) 1 := ⟨h.1, h.2.trans_lt hT⟩
  refine ⟨fun t h => X.smooth (ht h), fun k => ?_⟩
  have hbox (R : ℝ) : ContinuousOn (X.z k) (box T R) := by
    apply (X.conv k T R hT).continuousOn
    apply Eventually.frequently
    filter_upwards [X.covers hT] with r hr
    exact ((X.valid r).smooth.joint k).mono
      (prod_mono (Icc_subset_Icc_right hr) (subset_univ _))
  suffices hc : ContinuousOn (X.z k) (Icc 0 T ×ˢ univ) from
    hc.congr (fun p hp => congrFun (X.jet_eq (ht hp.1) k) p.2)
  rintro ⟨t, q⟩ hp
  have hr : q ∈ ball (0 : Phase) (‖q‖ + 1) := by simp
  refine (hbox (‖q‖ + 1) (t, q) ⟨hp.1, ball_subset_closedBall hr⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt
      (isOpen_ball.mem_nhds hr))] with p h h'
  exact ⟨h.1, ball_subset_closedBall h'⟩

/-- Pointwise convergence of the derivatives at the current time. -/
theorem tendsto_jet (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) (q : Phase) :
    Tendsto (fun r => iteratedFDeriv ℝ k (X.f r t) q) atTop
      (𝓝 (iteratedFDeriv ℝ k (X.solution t) q)) := by
  rw [X.jet_eq ht]
  exact X.tendsto_z ht k q

/-- The delays converge to the current time, including at time zero. -/
theorem tendsto_delay (ht : 0 ≤ t) :
    Tendsto (fun r => delay (X.index r) t) atTop (𝓝 t) := by
  have h := (tendsto_natCast_atTop_atTop.comp X.growth).const_div_atTop (1 : ℝ)
  simpa [delay, max_eq_left ht, Function.comp_def] using
    ((tendsto_const_nhds (x := t)).sub h).max (tendsto_const_nhds (x := (0 : ℝ)))

/-- The temporal Lipschitz estimate makes the effect of the delay vanish. -/
theorem tendsto_delayed_jet (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) (q : Phase) :
    Tendsto (fun r => iteratedFDeriv ℝ k (X.f r (delay (X.index r) t)) q) atTop
      (𝓝 (iteratedFDeriv ℝ k (X.solution t) q)) := by
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (X.tendsto_delay ht.1)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (X.tendsto_jet ht k q)
  let B := jetBound k t ‖q‖ (timeBound k t ε C)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ (by
    simpa only [mul_zero, zero_add] using (h₁.const_mul B).add h₂)
  filter_upwards [X.covers ht.2] with r hr
  exact (dist_triangle _ (iteratedFDeriv ℝ k (X.f r t) q) _).trans
    (add_le_add (jet_time (X.valid r) ht.2 hr (delay_mem _ ht.1) ⟨ht.1, le_rfl⟩
      (show q ∈ closedBall (0 : Phase) ‖q‖ by simp) k) le_rfl)

end Landau.Limit.Convergent
