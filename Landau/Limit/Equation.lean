module

public import Landau.Limit.Collision
public import Landau.Linear.Calculus

/-!
# Recovery of the nonlinear Landau equation

Section 3.3. We integrate (3.3) on a closed time interval, then use
dominated convergence to identify the time integral of the collision
term. The fundamental theorem of calculus gives (2.1), including at
time zero. Differentiating the integral identity in the phase variables
recovers the differentiated equation with the word held fixed.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau.Limit.Convergent
open Linear (SpatiallySmooth)

variable {ε T t : ℝ} {C : ℕ → ℝ} (X : Convergent ε C)

/-- Smoothness in phase and continuity of each derivative in time for
the untruncated nonlinear right-hand side. -/
theorem smooth_rhs (hT : T < 1) :
    SpatiallySmooth 0 T (fun t => movingRhs ε (1 - t) (X.solution t)) := by
  have hg := X.joint hT
  have hY (i : Fin 3) : SpatiallySmooth 0 T (fun t (_ : Phase) => yDir (1 - t) i) :=
    .spatial_const (by unfold yDir; fun_prop)
  have hA := spatiallySmooth_diffusion le_rfl hT hg
    (fun k => ⟨C k, fun t ht => X.norm k ⟨ht.1, ht.2.trans_lt hT⟩⟩)
  exact (SpatiallySmooth.const ε).mul
    ((SpatiallySmooth.sum Finset.univ fun i _ => SpatiallySmooth.sum Finset.univ fun j _ =>
      (hA i j).mul ((hg.deriv.deriv.clm_apply (hY i)).clm_apply (hY j))).add
        ((SpatiallySmooth.const (8 * Real.pi)).mul (hg.pow 2)))

/-- Integral identity for one approximate solution. -/
theorem integral_approx (r : ℕ) (ht : t ∈ Icc (0 : ℝ) (horizon (X.index r))) (q : Phase) :
    X.f r t q = X.f r 0 q + ∫ u in Ioc 0 t, X.rhs r u q := by
  have hg := X.valid r
  have hs : Icc 0 t ⊆ Icc 0 (horizon (X.index r)) := Icc_subset_Icc_right ht.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((hg.smooth.time q).mono hs) (fun u hu =>
      (hg.equation u (hs (Ioo_subset_Icc_self hu)) q).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
    (((hg.rhs_smooth.time q).mono hs).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_of_le ht.1] at h
  rw [rhs, h, add_sub_cancel]

/-- A compact time interval has a common integrable bound for the time
derivatives. The integral identity thus passes to the limit. -/
theorem integral (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    X.solution t q = X.solution 0 q + ∫ u in Ioc 0 t, movingRhs ε (1 - u) (X.solution u) q := by
  let B := jetBound 0 t ‖q‖ (timeBound 0 t ε C)
  have hc := X.covers ht.2
  have hd : Tendsto (fun r => ∫ u in Ioc 0 t, X.rhs r u q) atTop
      (𝓝 (∫ u in Ioc 0 t, movingRhs ε (1 - u) (X.solution u) q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards [hc] with r hr
      have hs : Ioc 0 t ⊆ Icc 0 (horizon (X.index r)) :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr)
      exact (((X.valid r).rhs_smooth.time q).mono hs).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hc] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnorm := norm_jet (g := X.rhs r) ht.2 (Ioc_subset_Icc_self hu)
        (show q ∈ Metric.closedBall (0 : Phase) ‖q‖ by simp)
        (rhs_norm (X.valid r) ht.2 hr (Ioc_subset_Icc_self hu) 0)
      rw [jet, norm_iteratedFDeriv_zero] at hnorm
      exact hnorm
    · exact integrable_const B
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact X.tendsto_rhs ⟨hu.1.le, hu.2.trans_lt ht.2⟩ (n := 0) Fin.elim0 q
  refine tendsto_nhds_unique (X.tendsto_value ht q)
    (((X.tendsto_value ⟨le_rfl, zero_lt_one⟩ q).add hd).congr' ?_)
  filter_upwards [hc] with r hr
  exact (X.integral_approx r ⟨ht.1, hr⟩ q).symm

/-- Classical equation on each compact time slab. -/
theorem equation (hT : T < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    HasDerivWithinAt (fun r => X.solution r q) (movingRhs ε (1 - t) (X.solution t) q)
      (Icc 0 T) t :=
  Linear.hasDerivWithinAt_of_integral ((X.smooth_rhs hT).time q)
    (fun _ hu => X.integral ⟨hu.1, hu.2.trans_lt hT⟩ q) ht

/-- Differentiated moving equation on the whole pre-focusing interval. -/
theorem dt (ht : t ∈ Ico (0 : ℝ) 1) {n : ℕ} (I : Word n) (a : ℝ) (q : Phase) :
    HasDerivWithinAt (fun r => mixed I a (X.solution r) q)
      (mixed I a (movingRhs ε (1 - t) (X.solution t)) q) (Ico 0 1) t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have h := Bernstein.mixed_hasDerivWithinAt (X.joint hT) (X.smooth_rhs hT)
    (X.equation hT) I a ⟨ht.1, htT.le⟩ q
  apply h.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)]
    with u hu huT
  exact ⟨hu.1, huT.le⟩

/-- All of (2.1) and (3.1)–(3.2) follow for the actual limit. -/
theorem controlled : Controlled ε C X.solution :=
  ⟨(X.valid 0).pos, (X.valid 0).small, (X.valid 0).one_le, X.initial_eq,
    fun _ ht => X.lower ht, fun _ ht => X.smooth ht, fun _ ht => X.joint ht.2,
    fun _ ht => X.potential ht, fun _ ht => X.close ht, fun k _ ht => X.norm k ht,
    fun I a _ ht => X.dt ht I a, fun I _ ht => X.rhs_bound ht I⟩

end Landau.Limit.Convergent
