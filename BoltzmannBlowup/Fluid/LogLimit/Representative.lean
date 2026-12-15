module

public import BoltzmannBlowup.Fluid.LogLimit.Series

/-!
# The measurable limit and its logarithmic trajectories

Remark 4 (`sec:conclude`). We define one density on space-time by the
pointwise lower limit with nonnegative part. Almost every free line
sees genuine convergence of the whole selected sequence at every
nonnegative time. In particular no exceptional times remain after
changing variables back to fixed phase coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

/-- A single measurable candidate on all of space-time. At negative
times we use the time-zero data. -/
def candidate (F : ℕ → Gas) : Gas := fun t x v =>
  max 0 (liminf (fun n => F n (max 0 t) x v) atTop)

variable {ε t : ℝ} {a : ℕ → ℝ} {f : Vel → Vel → ℝ} {F : ℕ → Gas}
  {E : ℕ → Phase → ℝ} {z : Phase} {i : ℕ}

/-- Measurability follows directly from the approximants. -/
theorem candidate_measurable (h : Approximation ε f a F) :
    Measurable (fun z : ℝ × Phase => candidate F z.1 z.2.1 z.2.2) := by
  have hm (n : ℕ) : Continuous
      (fun z : ℝ × Phase => F n (max 0 z.1) z.2.1 z.2.2) :=
    ContinuousOn.comp_continuous (h.solution n).joint
      (f := fun z : ℝ × Phase => (max 0 z.1,z.2)) (by fun_prop)
      (fun _ => ⟨le_max_left ..,trivial⟩)
  exact measurable_const.max (Measurable.liminf fun n => (hm n).measurable)

/-- Nonnegativity is enforced even on exceptional lines. -/
theorem candidate_nonneg (F : ℕ → Gas) (t : ℝ) (x v : Vel) :
    0 ≤ candidate F t x v := le_max_left ..

/-- At nonnegative times any pointwise limit agrees with the candidate. -/
theorem candidate_eq (h : Approximation ε f a F) (ht : 0 ≤ t)
    {x v : Vel} {L : ℝ} (hl : Tendsto (fun n => F n t x v) atTop (𝓝 L)) :
    candidate F t x v = L := by
  have hn : 0 ≤ L :=
    ge_of_tendsto hl (Eventually.of_forall fun n => ((h.solution n).positive _ ht x v).le)
  rw [candidate,max_eq_right ht,hl.liminf_eq,max_eq_right hn]

/-- Agreement with the exact initial data at every phase point. -/
theorem candidate_initial (h : Approximation ε f a F) : candidate F 0 = f := by
  funext x v
  refine candidate_eq h le_rfl (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.initial (max ‖x‖ ‖v‖)] with n hn
  exact (hn x v (le_max_left ..) (le_max_right ..)).symm

/-- Every fixed space-time segment lies in all sufficiently large boxes. -/
theorem eventually_block (U : ℝ) (z : Phase) :
    ∀ᶠ i : ℕ in atTop, z ∈ block (i+1) (i+1) ∧ U ≤ (i:ℝ)+1 := by
  have he (r : ℝ) : ∀ᶠ i : ℕ in atTop, r ≤ (i:ℝ)+1 :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).mono
      fun _ hi => hi.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [he ‖z.1‖,he ‖z.2‖,he U] with i hi hj hk
  exact ⟨mem_block.mpr ⟨hi,hj⟩,hk⟩

/-- Once inside the good cylinder, the entire subsequent sequence of
logarithmic trajectory differences is controlled. -/
theorem Budget.shift_dist (h : Budget ε F E) (hz : z ∈ block (i+1) (i+1))
    (ht : t ∈ Icc (0:ℝ) (i+1)) (k : ℕ) :
    dist (trajectory ε (F (k+i)) z t)
      (trajectory ε (F (k.succ+i)) z t) ≤ E (k+i) z := by
  have he : (i:ℝ)+1 ≤ (↑(k+i):ℝ)+1 :=
    add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left i k)) _
  obtain ⟨hx,hv⟩ := mem_block.mp hz
  rw [Real.dist_eq,Nat.succ_add]
  exact h.bound _ _ (mem_block.mpr ⟨hx.trans he,hv.trans he⟩) _ ⟨ht.1,ht.2.trans he⟩

/-- At any initial point with a summable cost, the logarithms converge
and exponentiation gives the required density limit. -/
theorem Budget.pointwise (h : Budget ε F E) (ha : Approximation ε f a F)
    (hs : Summable (fun n => E n z)) (ht : 0 ≤ t) :
    Tendsto (fun n => F n t (freeX ε t z.1 z.2) z.2) atTop
      (𝓝 (candidate F t (freeX ε t z.1 z.2) z.2)) := by
  obtain ⟨n,hz,hn⟩ := (eventually_block t z).exists
  have hc := cauchySeq_of_dist_le_of_summable
    (f := fun k => trajectory ε (F (k+n)) z t) (fun k => E (k+n) z)
    (h.shift_dist hz ⟨ht,hn⟩) ((summable_nat_add_iff n).mpr hs)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  have hl : Tendsto (fun k => trajectory ε (F k) z t) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat n).mp hL
  have hh : Tendsto (fun k => F k t (freeX ε t z.1 z.2) z.2) atTop
      (𝓝 (Real.exp L - 1)) := by
    refine (((Real.continuous_exp.tendsto _).comp hl).sub tendsto_const_nhds).congr' ?_
    refine Eventually.of_forall fun k => ?_
    dsimp only [Function.comp_apply,trajectory]
    rw [Real.exp_log (add_pos zero_lt_one ((ha.solution k).positive _ ht _ _)),add_sub_cancel_left]
  rwa [candidate_eq ha ht hh]

/-- The quantitative bound from index `i` to the limiting logarithm. -/
theorem Budget.log_bound (h : Budget ε F E) (ha : Approximation ε f a F)
    (hs : Summable (fun n => E n z)) (hz : z ∈ block (i+1) (i+1))
    (ht : t ∈ Icc (0:ℝ) (i+1)) :
    dist (trajectory ε (F i) z t) (trajectory ε (candidate F) z t) ≤
      remainder E i z := by
  have hl : Tendsto (fun k => trajectory ε (F k) z t) atTop
      (𝓝 (trajectory ε (candidate F) z t)) :=
    (tendsto_const_nhds.add (h.pointwise ha hs ht.1)).log
      (add_pos_of_pos_of_nonneg zero_lt_one (candidate_nonneg ..)).ne'
  simpa only [zero_add,remainder] using dist_le_tsum_of_dist_le_of_tendsto₀
    (f := fun k => trajectory ε (F (k+i)) z t) (fun k => E (k+i) z)
    (h.shift_dist hz ht) ((summable_nat_add_iff i).mpr hs)
    ((tendsto_add_atTop_iff_nat i).mpr hl)

/-- Uniform convergence of the logarithms on bounded time intervals
along almost every trajectory. -/
theorem Budget.uniform (h : Budget ε F E) (ha : Approximation ε f a F) :
    ∀ᵐ z ∂volume.prod volume, ∀ U : ℝ,
      TendstoUniformlyOn (fun i => trajectory ε (F i) z)
        (trajectory ε (candidate F) z) atTop (Icc 0 U) := by
  filter_upwards [h.summable] with z hs U
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [eventually_block U z,
    (tendsto_sum_nat_add (fun n => E n z)).eventually (gt_mem_nhds hδ)] with i hi he t ht
  rw [dist_comm]
  exact (h.log_bound ha hs hi.1 ⟨ht.1,ht.2.trans hi.2⟩).trans_lt he

/-- Returning to fixed phase coordinates at each time preserves the
almost everywhere convergence. -/
theorem Budget.limit (h : Budget ε F E) (ha : Approximation ε f a F) :
    Limit f F (candidate F) := by
  refine ⟨candidate_measurable ha,fun t _ => candidate_nonneg F t,candidate_initial ha,?_⟩
  intro t ht
  filter_upwards [(measurePreserving_flight_shear ((-t)/ε)).quasiMeasurePreserving.ae
    h.summable] with z hz
  have hs : Summable (fun n => E n (freeX ε (-t) z.1 z.2,z.2)) := hz
  simpa only [Mild.freeX_add,add_neg_cancel,Mild.freeX_zero] using h.pointwise ha hs ht

end LogLimit
end BoltzmannBlowup.Fluid.Global
