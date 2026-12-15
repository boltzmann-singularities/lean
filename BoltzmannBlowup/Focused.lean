module

public import BoltzmannBlowup.Mild.Classical
public import BoltzmannBlowup.Phase.Before
public import BoltzmannBlowup.Main

/-!
# The Picard limit and the clauses of Theorem 1

The witness for `theo:main` is `focused`, the pointwise limit of the
positive iteration of §2.3. The parameter `k` includes both endpoint
kernels. We prove the initial assertions and collect the consequences
of the smoothness step in §2.5 for a single representative. The bound
and the conservation assertions hold through the continuation.
`existsUnique_mildFixedPoint` gives pointwise uniqueness within the
construction ball of (2.5), `eq:map`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- The universal amplitude allowed by the estimates of §2.2 is strictly positive. -/
theorem SmallData.threshold_pos : 0 < SmallData.threshold := by
  unfold SmallData.threshold
  positivity

/-- The regularity assertions about (1.2) need no upper bound on its amplitude. -/
theorem initialRegularity_holds (k : Kernel) (hd : 0 < d) : InitialRegularity k d := by
  obtain ⟨hm, hb⟩ := InitialChain.datum_Cb k d
  exact ⟨datum_pos hd k, datum_analytic k d, hm, hb, datum_phase_sobolev k d⟩

/-- Pointwise limit of the iterates starting with zero in the mild equation. -/
def focused (k : Kernel) (d : ℝ) : Gas := fun t x v =>
  limUnder atTop (fun n => picard (mildMap k d) n t x v)

/-- The explicit limit solves the mild fixed point equation in the weighted ball. -/
theorem focused_isMildFixedPoint (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    IsMildFixedPoint k d (focused k d) := by
  obtain ⟨g, hg, hlim⟩ := exists_mildFixedPoint k hd hs
  have he : focused k d = g := funext fun t => funext fun x => funext fun v =>
    (hlim t x v).limUnder_eq
  exact he.symm ▸ hg

/-- For (2.5), the geometric bound holds against every fixed point in
the ball. Its representative therefore agrees everywhere with `focused`. -/
theorem IsMildFixedPoint.eq_focused (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) : f = focused k d := by
  funext t x v
  have h : Tendsto (fun n => picard (mildMap k d) n t x v) atTop (𝓝 (f t x v)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hlim : Tendsto (fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * d)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact ((hf.picard_gap hd hs n t x v).trans
      (mul_le_of_le_one_right (by positivity) (envelope_le_one k t x v))).trans_lt hn
  exact h.limUnder_eq.symm

/-- There is precisely one fixed point of the attenuated map in the
positive weighted ball. This conclusion uses the ball also after time one. -/
theorem existsUnique_mildFixedPoint (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) : ∃! f : Gas, IsMildFixedPoint k d f :=
  ⟨focused k d, focused_isMildFixedPoint k hd hs, fun _ hf => hf.eq_focused hd hs⟩

/-- A phase slice of a jointly smooth solution is smooth also at initial time. -/
theorem phase_slice_smooth
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) := by
  have hp : ContDiff ℝ ∞ (fun z : Vel × Vel => (t, z)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp (hsm.comp hp.contDiffOn fun _ _ => ⟨ht, mem_univ _⟩)

/-- Assembly of the solution clauses from the mild equation and the smoothness step. -/
theorem IsMildFixedPoint.focusing_of_smooth (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ)) :
    FocusingSolution k d f := by
  have hcons := hf.conservativeMildOn_global hd hs
  refine ⟨hf.initial, hcons, fun t ht x v => ⟨hf.pos_global hd ht x v, hf.le_profile t x v⟩,
    hsm, hf.sobolev_before hd hs,
    fun t ht x v => ⟨hf.1.gain_integrable t x v, hf.1.loss_integrable ht.2.ne x v⟩,
    fun _ ht => hf.equation_before hd hs ht, fun _ ht => hf.integrals_global hd hs ht,
    fun _ hg => unique_before_focus_ae hd (hcons 2) hf.1 hg, hf.breakdown hd hs,
    hf.spatial_obstruction hd hs ?_⟩
  intro t ht
  have hp : ContDiff ℝ ∞ (fun x : Vel => (x, (0 : Vel))) := contDiff_id.prodMk contDiff_const
  exact (phase_slice_smooth hsm (show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩)).comp hp

end BoltzmannBlowup
