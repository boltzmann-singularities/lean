module

public import BoltzmannSoft.Plane.Mild.Time
public import BoltzmannSoft.Plane.Mild.Equation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Joint continuity and the characteristic derivative

In §2.2 following `eq:approx` (2.5), uniform convergence in the weighted
ball gives a jointly continuous representative alongside the mild equation.
Theorem `IsMildFixedPoint.hasDerivAt` differentiates it on every free line
before focusing, including the stationary line of `eq:loss` (1.3).

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Plane

variable {k : Kernel} {R d L : ℝ} {f : Gas} {a : Vel → Vel → ℝ}

/-- Positive iteration preserves joint continuity on the closed slab. -/
theorem GasBall.positiveMap_continuous (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ha : Continuous (fun z : Vel × Vel => a z.1 z.2)) (hL : inTime k L) :
    ContinuousTo L (positiveMap k a f) := by
  let S := {z : ℝ × Vel × Vel | z.1 ∈ Icc (0 : ℝ) L}
  let G := fun z : ℝ × Vel × Vel =>
    attenuation k f 0 z.1 z.2.1 z.2.2 * a (z.2.1 - z.1 • z.2.2) z.2.2 +
      integratedGain k f z.1 z.2.1 z.2.2
  have hG : ContinuousOn G S := by
    intro z hz
    have hid : Tendsto (fun w => w) (𝓝[S] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hT := hid.fst_nhds
    have hX := hid.snd_nhds.fst_nhds
    have hV := hid.snd_nhds.snd_nhds
    have hI : ∀ᶠ w in 𝓝[S] z, w.1 ∈ Icc (0 : ℝ) L := eventually_mem_nhdsWithin
    have hfree := (ha.tendsto _).comp ((hX.sub (hT.smul hV)).prodMk_nhds hV)
    exact ((hf.attenuation_tendsto hc le_rfl hz hT hI hX hV).mul hfree).add
      (hf.integratedGain_tendsto hc hz hT hI hX hV)
  exact hG.congr fun _ hz => ite_eq_left ⟨hz.1, hL.mono hz.2⟩

/-- Positive iteration preserves joint continuity on the closed slab. -/
theorem GasBall.mildMap_continuous (hf : GasBall k R f) (hc : SlabContinuous f)
    (d : ℝ) : SlabContinuous (mildMap k d f) :=
  hf.positiveMap_continuous (a := datum k d) hc (datum_smooth k d).continuous (inTime_two k)

/-- Every positive iterate is jointly continuous on the closed slab. -/
theorem positiveMap_picard_continuous (ha : AdmissibleDatum k d a) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) (hL : inTime k L) :
    ContinuousTo L (picard (positiveMap k a) n) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact (positiveMap_picard_ball ha hd hs n).positiveMap_continuous ih ha.continuous hL


/-- Joint continuity of every iterate up to each admissible time. -/
theorem mildMap_picard_continuous_global (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) {L : ℝ} (hL : inTime k L) :
    ContinuousTo L (picard (mildMap k d) n) :=
  positiveMap_picard_continuous (admissible_datum k hd) hd hs n hL

/-- Every positive iterate is jointly continuous on the closed slab. -/
theorem mildMap_picard_continuous (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) :
    SlabContinuous (picard (mildMap k d) n) :=
  positiveMap_picard_continuous (admissible_datum k hd) hd hs n (inTime_two k)

/-- Uniform convergence on all phase space of the Picard sequence with the
geometric error estimate from the contraction. -/
theorem IsPositiveSolution.uniformOn (hf : IsPositiveSolution k d a f)
    (ha : AdmissibleDatum k d a)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    TendstoUniformlyOn
      (fun n (z : ℝ × Vel × Vel) => picard (positiveMap k a) n z.1 z.2.1 z.2.2)
      (fun z => f z.1 z.2.1 z.2.2) atTop (Ici 0 ×ˢ univ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have h : Tendsto (fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * d)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  intro z _
  rw [dist_comm, Real.dist_eq]
  exact ((hf.picard_gap ha hd hs n _ _ _).trans
    (mul_le_of_le_one_right (by positivity) (envelope_le_one _ _ _ _))).trans_lt hn

/-- Joint continuity for the solution with general continuous data. -/
theorem IsPositiveSolution.continuousOn (hf : IsPositiveSolution k d a f)
    (ha : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (hL : inTime k L) : ContinuousTo L f := by
  unfold ContinuousTo
  have hsub : {z : ℝ × Vel × Vel | z.1 ∈ Icc (0 : ℝ) L} ⊆ Ici 0 ×ˢ univ :=
    fun _ hz => ⟨hz.1, mem_univ _⟩
  apply ((hf.uniformOn ha hd hs).mono hsub).continuousOn
  exact (Eventually.of_forall fun n => positiveMap_picard_continuous ha hd hs n hL).frequently

/-- The same representative works through all admissible times. -/
theorem IsMildFixedPoint.continuousOn_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hL : inTime k L) : ContinuousTo L f :=
  IsPositiveSolution.continuousOn hf (admissible_datum k hd) hd hs hL

/-- When the small-velocity time integral converges, the solution is
jointly continuous on the entire future half-space. -/
theorem IsMildFixedPoint.continuousOn_future (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hγ : -1 < k.γ) : FutureContinuous f :=
  futureContinuous_of_forall fun _ => hf.continuousOn_global hd hs (.inl hγ)

/-- Uniform convergence on all phase space of the Picard sequence with the
geometric error estimate from the contraction. -/
theorem IsMildFixedPoint.uniformOn (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    TendstoUniformlyOn
      (fun n (z : ℝ × Vel × Vel) => picard (mildMap k d) n z.1 z.2.1 z.2.2)
      (fun z => f z.1 z.2.1 z.2.2) atTop {z | z.1 ∈ Icc (0 : ℝ) 2} :=
  (IsPositiveSolution.uniformOn hf (admissible_datum k hd) hd hs).mono
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

/-- Continuity through the focusing time, with the fixed representative
on both sides of the slab. -/
theorem IsMildFixedPoint.continuousOn (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) {z | z.1 ∈ Icc (0 : ℝ) 2} :=
  (hf.uniformOn hd hs).continuousOn
    (Eventually.of_forall (mildMap_picard_continuous k hd hs)).frequently

/-- Ordinary joint continuity at any interior time, in particular at t = 1. -/
theorem IsMildFixedPoint.continuousAt (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2)
    (x v : Vel) :
    ContinuousAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (t,x,v) := by
  apply (hf.continuousOn hd hs).continuousAt
  exact (continuous_fst.tendsto (t,x,v)).eventually (Icc_mem_nhds ht.1 ht.2)

/-- Joint continuity at time one for all positions and velocities. -/
theorem IsMildFixedPoint.continuousAtFocus (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : ContinuousAtFocus f :=
  hf.continuousAt hd hs (t := 1) (by norm_num)

private theorem time_before_focus {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ∈ Icc (0 : ℝ) 2 ∧ ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 2 := by
  have ht2 : t < 2 := by linarith only [ht.2]
  exact ⟨⟨ht.1.le,ht2.le⟩,Icc_mem_nhds ht.1 ht2⟩

/-- The characteristic derivative is classical at every pre-focus point.
It follows by differentiating the integrated equation with continuous
collision terms. -/
theorem IsMildFixedPoint.hasDerivAt (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (y v : Vel) :
    HasDerivAt (fun s => f s (y + s • v) v)
      (gain k f f t (y + t • v) v - f t (y + t • v) v * loss k f t (y + t • v) v) t := by
  let H := fun u : ℝ => gain k f f u (y + u • v) v -
    f u (y + u • v) v * loss k f u (y + u • v) v
  have hc : SlabContinuous f := hf.continuousOn hd hs
  have hH (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousAt H r := by
    obtain ⟨hr',hI⟩ := time_before_focus hr
    have hX : Tendsto (fun u : ℝ => y + u • v) (𝓝 r) (𝓝 (y + r • v)) :=
      (show Continuous (fun u : ℝ => y + u • v) by fun_prop).tendsto r
    have hT : Tendsto (fun u => u) (𝓝 r) (𝓝 r) := tendsto_id
    have hV : Tendsto (fun _ : ℝ => v) (𝓝 r) (𝓝 v) := tendsto_const_nhds
    exact (hf.1.gain_tendsto hc hr' hr.2.ne hT hI hX hV).sub
      ((hc.tendsto hr' hT hI hX hV).mul (hf.1.loss_tendsto hc hr' hr.2.ne hT hI hX hV))
  have hi : IntegrableOn H (Icc (0 : ℝ) 2) := (hf.gain_integrable y v).sub (hf.loss_integrable y v)
  obtain ⟨ht',he⟩ := time_before_focus ht
  have hi' : IntervalIntegrable H volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht'.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl ht'.2))
  have h := intervalIntegral.integral_hasDerivAt_right hi'
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hH t ht) (hH t ht)
  refine (h.const_add (datum k d y v)).congr_of_eventuallyEq ?_
  filter_upwards [he] with u hu
  rw [hf.equation_initial hu, intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]

end BoltzmannSoft.Plane
