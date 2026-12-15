module

public import BoltzmannBlowup.Mild.General
public import BoltzmannBlowup.Truncation.Datum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pointwise convergence of the truncated solutions

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`). For the positive
iteration (2.5), `eq:map`, dominated convergence applies first to the
velocity and angular integrals and then to the integrals along the
line. The estimates (2.2), `eq:line`, allow the line to pass through
time one. We prove `tendsto_positiveMap` and then use the uniform
contraction in `tendsto_solutionFor`. The Gaussian truncations give
`tendsto_truncated_solution`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {k : Kernel} {R d : ℝ} {F : ι → Gas} {f : Gas}
  {A : ι → Vel → Vel → ℝ} {a : Vel → Vel → ℝ}

/-- Pointwise convergence within one ball gives convergence of the loss
at all times other than the focus. -/
theorem tendsto_loss_of_pointwise (hF : ∀ i, GasBall k R (F i))
    (h : ∀ t x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    Tendsto (fun i => loss k (F i) t x v) l (𝓝 (loss k f t x v)) := by
  have hb : GasBall k 1 (envelope k) := by
    refine ⟨?_, fun s y w => ⟨(envelope_pos ..).le, by rw [one_mul]⟩⟩
    unfold BorelGas envelope profile bracket focusY
    fun_prop
  unfold loss
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => ((hF i).loss_integrable ht x v).aestronglyMeasurable)
    ?_ ((hb.loss_integrable ht x v).const_mul R) ?_
  · refine Eventually.of_forall fun i => Eventually.of_forall fun w => ?_
    have hp := Real.rpow_nonneg (norm_nonneg (v-w)) k.γ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, mul_left_comm R]
    exact mul_le_mul_of_nonneg_left ((hF i).abs_le t x w) hp
  · exact Eventually.of_forall fun w => (h t x w).const_mul _

/-- The instantaneous gain majorant even permits convergence at the focus. -/
theorem tendsto_gain_of_pointwise (hF : ∀ i, GasBall k R (F i))
    (h : ∀ t x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    (t : ℝ) (x v : Vel) :
    Tendsto (fun i => gain k (F i) (F i) t x v) l (𝓝 (gain k f f t x v)) := by
  unfold gain
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => ((hF i).gain_integrable t x v).aestronglyMeasurable)
    ?_ ((envelope_gain_instant k t x v).1.const_mul (R * R)) ?_
  · exact Eventually.of_forall fun i => Eventually.of_forall
      (gainTerm_bound k (f := F i) (g := F i) ((hF i).abs_le t x) ((hF i).abs_le t x) v)
  · exact Eventually.of_forall fun z =>
      ((h t x (postV v z.1 z.2.val)).mul (h t x (postW v z.1 z.2.val))).const_mul _

/-- The loss integral is unchanged by excluding the exceptional time one.
The line estimate supplies the common integrable bound. -/
theorem tendsto_attenuation_of_pointwise (hF : ∀ i, GasBall k R (F i))
    (h : ∀ t x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    {u : ℝ} (hu : 0 ≤ u) (t : ℝ) (x v : Vel) :
    Tendsto (fun i => attenuation k (F i) u t x v) l (𝓝 (attenuation k f u t x v)) := by
  have hsub : Icc u t ⊆ Icc 0 t := Icc_subset_Icc hu le_rfl
  have hi := ((envelope_loss_on_line_on t k t x v).2.1.mono_set hsub).integrable.const_mul R
  unfold attenuation
  refine Tendsto.rexp (Tendsto.neg (tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i =>
      (((hF i).loss_line_integrable_on t t x v).mono_set hsub).integrable.aestronglyMeasurable)
    ?_ hi ?_))
  · refine Eventually.of_forall fun i => ae_restrict_of_ae_restrict_of_subset hsub ?_
    filter_upwards [weighted_loss_ae_on t k (hF i).1 ((hF i).bound_on t) t x v] with s hs
    rw [Real.norm_eq_abs]
    exact hs.2
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with s hs
    exact tendsto_loss_of_pointwise hF h hs _ _

/-- The positive gain term passes to the limit along every free line. -/
theorem tendsto_integratedGain_of_pointwise (hF : ∀ i, GasBall k R (F i))
    (h : ∀ t x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    (t : ℝ) (x v : Vel) :
    Tendsto (fun i => integratedGain k (F i) t x v) l (𝓝 (integratedGain k f t x v)) := by
  have hi := (envelope_gain_on_line_on t k t x v).2.1.integrable.const_mul (R * R)
  unfold integratedGain
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i =>
      ((hF i).damped_gain_integrable_global x v).integrable.aestronglyMeasurable)
    ?_ hi ?_
  · refine Eventually.of_forall fun i => ?_
    have hf := hF i
    filter_upwards [weighted_gain_ae_on t k hf.1 hf.1 (hf.bound_on t) (hf.bound_on t) t x v,
      ae_restrict_mem measurableSet_Icc] with u hg hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (attenuation_pos ..)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.attenuation_le_global hu.1 x v)).trans hg.2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (tendsto_attenuation_of_pointwise hF h hu.1 t x v).mul
      (tendsto_gain_of_pointwise hF h u _ _)

/-- The initial data and the argument of (2.5) may converge simultaneously. -/
theorem tendsto_positiveMap (hF : ∀ i, GasBall k R (F i))
    (h : ∀ t x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    (hA : ∀ x v, Tendsto (fun i => A i x v) l (𝓝 (a x v))) (t : ℝ) (x v : Vel) :
    Tendsto (fun i => positiveMap k (A i) (F i) t x v) l (𝓝 (positiveMap k a f t x v)) := by
  by_cases ht : 0 ≤ t
  · simp only [positiveMap, ite_eq_left ht]
    exact ((tendsto_attenuation_of_pointwise hF h le_rfl t x v).mul (hA _ _)).add
      (tendsto_integratedGain_of_pointwise hF h t x v)
  · simp only [positiveMap, ite_eq_right ht]
    exact tendsto_const_nhds

/-- For any admissible family in a common small ball, the successive
Picard approximations depend pointwise continuously on the datum. -/
theorem tendsto_positive_picard (hA : ∀ i, AdmissibleDatum k d (A i))
    (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (h : ∀ x v, Tendsto (fun i => A i x v) l (𝓝 (a x v))) (n : ℕ) (t : ℝ) (x v : Vel) :
    Tendsto (fun i => picard (positiveMap k (A i)) n t x v) l
      (𝓝 (picard (positiveMap k a) n t x v)) := by
  induction n generalizing t x v with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    exact tendsto_positiveMap (fun i => positiveMap_picard_ball (hA i) hd hs n) ih h t x v

/-- The contraction rate is uniform over the family. Thus convergence
at every fixed iteration passes to the solutions at every point. -/
theorem tendsto_solutionFor (hA : ∀ i, AdmissibleDatum k d (A i))
    (ha : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (h : ∀ x v, Tendsto (fun i => A i x v) l (𝓝 (a x v))) (t : ℝ) (x v : Vel) :
    Tendsto (fun i => solutionFor k (A i) t x v) l (𝓝 (solutionFor k a t x v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  have hlim : Tendsto (fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n * envelope k t x v)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (2*d)).mul_const (envelope k t x v)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  have hgap (b : Vel → Vel → ℝ) (hb : AdmissibleDatum k d b) :
      dist (picard (positiveMap k b) n t x v) (solutionFor k b t x v) < ε/3 := by
    rw [Real.dist_eq]
    exact ((hb.solution hd hs).picard_gap hb hd hs n t x v).trans_lt hn
  have hp := tendsto_positive_picard hA hd hs h n t x v
  filter_upwards [Metric.tendsto_nhds.mp hp _ he] with i hi
  refine (dist_triangle _ (picard (positiveMap k (A i)) n t x v) _).trans_lt ?_
  rw [dist_comm (solutionFor k (A i) t x v)]
  refine (add_le_add le_rfl (dist_triangle _ (picard (positiveMap k a) n t x v) _)).trans_lt ?_
  linarith only [hgap _ (hA i), hi, hgap _ ha]

/-- The Gaussian truncations lie in the same admissible ball. -/
theorem admissible_truncatedDatum (k : Kernel) (hd : 0 < d) (R : ℝ) :
    AdmissibleDatum k d (truncatedDatum k d R) :=
  ⟨(truncatedDatum_smooth k d R).continuous, fun x v =>
    ⟨truncatedDatum_nonneg k hd.le R x v, truncatedDatum_le_envelope k hd.le R x v⟩⟩

/-- Pointwise convergence in the final paragraph of §2.9, valid for
all times including the focus. -/
theorem tendsto_truncated_solution (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (t : ℝ) (x v : Vel) :
    Tendsto (fun R => solutionFor k (truncatedDatum k d R) t x v) atTop
      (𝓝 (solutionFor k (datum k d) t x v)) :=
  tendsto_solutionFor (admissible_truncatedDatum k hd) (admissible_datum k hd) hd hs
    (tendsto_truncatedDatum k d) t x v

end BoltzmannBlowup
