module

public import BoltzmannBlowup.Criterion.LogTail
public import BoltzmannBlowup.Mild.General
public import BoltzmannBlowup.Singularity.Fatou

/-!
# The criterion for divergence of the frequency

The first paragraph of §2.9 (`sec:schwartz`, Remark 3) gives both
directions of the frequency criterion. `GasBall.frequency_of_supMoment`
controls every time slice by the left side of `eq:moment` (1.5).
`IsPositiveSolution.frequency_liminf` uses Fatou's lemma on the lower
barrier of `eq:bounds` (2.6). We use extended nonnegative integrals here
so the lower bound also applies to infinite initial moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Set Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {R d : ℝ} {g : Vel → Vel → ℝ} {f : Gas}

/-- A finite moment of the time and space supremum bounds the genuine
frequency at the origin uniformly, including the focusing time. -/
theorem GasBall.frequency_of_supMoment (hf : GasBall k R f)
    (hM : supMoment k (futureSup f) < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v => speed k v * f t 0 v) ∧
      frequency k f t ≤ (supMoment k (futureSup f)).toReal := by
  have hm : Measurable (f t 0) :=
    (show Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) from hf.1).comp
      (show Measurable (fun v : Vel => (t, (0 : Vel), v)) by fun_prop)
  have hp (v : Vel) : 0 ≤ speed k v := Real.rpow_nonneg (norm_nonneg _) _
  have hn : 0 ≤ᵐ[volume] (fun v => speed k v * f t 0 v) :=
    ae_of_all _ fun v => mul_nonneg (hp v) (hf.nonneg _ _ _)
  have hu : (∫⁻ v, ENNReal.ofReal (speed k v * f t 0 v)) ≤ supMoment k (futureSup f) := by
    refine lintegral_mono fun v => ?_
    rw [ENNReal.ofReal_mul (hp v)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (speed_le_moment_weight k v))
      (le_futureSup f ht 0 v)
  have hi : Integrable (fun v => speed k v * f t 0 v) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((speed_measurable k).mul hm).aestronglyMeasurable hn).mp (hu.trans_lt hM).ne
  refine ⟨hi, (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp ?_⟩
  rw [frequency, ofReal_integral_eq_lintegral_ofReal hi hn]
  exact hu

/-- Every finite bound on the moment of the solution rules out the first
limit of `eq:sing` (1.3). -/
theorem GasBall.not_frequency_atTop_of_supMoment (hf : GasBall k R f)
    (hM : supMoment k (futureSup f) < ⊤) :
    ¬ Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop := by
  intro h
  have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, hgt⟩ :=
    (ht.and (h.eventually (eventually_gt_atTop (supMoment k (futureSup f)).toReal))).exists
  exact hgt.not_ge (hf.frequency_of_supMoment hM ht.1.le).2

/-- Quantitative Fatou lower bound on the focusing frequency from
`eq:bounds`, without any assumption that the diagonal is maximising. -/
theorem IsPositiveSolution.frequency_liminf (hf : IsPositiveSolution k d g f)
    (hg : AdmissibleDatum k d g) :
    ENNReal.ofReal (exp (-(SmallData.lineConstant * (2 * d)))) *
        (∫⁻ v, ENNReal.ofReal (speed k v * g (-v) v)) ≤
      liminf (fun t => ENNReal.ofReal (frequency k f t)) (𝓝[<] (1 : ℝ)) := by
  let c := exp (-(SmallData.lineConstant * (2 * d)))
  let G := fun (t : ℝ) (v : Vel) => c * (speed k v * g (0 - t • v) v)
  have hc : 0 < c := exp_pos _
  have hp (v : Vel) : 0 ≤ speed k v := Real.rpow_nonneg (norm_nonneg _) _
  have hm (t : ℝ) : Measurable (G t) :=
    measurable_const.mul ((speed_measurable k).mul
      (hg.continuous.measurable.comp
        (show Measurable (fun v : Vel => (0 - t • v, v)) by fun_prop)))
  have ht (v : Vel) : Continuous (fun t => G t v) :=
    continuous_const.mul (continuous_const.mul
      (hg.continuous.comp (show Continuous (fun t : ℝ => (0 - t • v, v)) by fun_prop)))
  have hfat := lintegral_liminf_le' (u := 𝓝[<] (1 : ℝ))
    (f := fun t v => ENNReal.ofReal (G t v)) (μ := volume)
    (fun t => (hm t).aemeasurable.ennreal_ofReal)
  have hlim (v : Vel) :
      liminf (fun t => ENNReal.ofReal (G t v)) (𝓝[<] (1 : ℝ)) =
        ENNReal.ofReal c * ENNReal.ofReal (speed k v * g (-v) v) := by
    rw [(ENNReal.tendsto_ofReal (ht v).continuousWithinAt).liminf_eq]
    simp only [G, one_smul, zero_sub, ENNReal.ofReal_mul hc.le]
  simp only [hlim, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfat
  refine hfat.trans (liminf_le_liminf ?_)
  have hu : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [hu] with t ht
  have hi : Integrable (fun v => speed k v * f t 0 v) := by
    simpa only [speed, zero_sub, norm_neg] using hf.1.loss_integrable ht.2.ne 0 0
  have hn : 0 ≤ᵐ[volume] (fun v => speed k v * f t 0 v) :=
    ae_of_all _ fun v => mul_nonneg (hp v) (hf.1.nonneg _ _ _)
  rw [frequency, ofReal_integral_eq_lintegral_ofReal hi hn]
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  unfold G
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.bounds hg ht.1.le 0 v).1 (hp v)

/-- The divergent initial moment forces the first limit in (1.3)
when the focusing line attains the spatial supremum. -/
theorem IsPositiveSolution.frequency_atTop_of_supMoment (hf : IsPositiveSolution k d g f)
    (hg : AdmissibleDatum k d g) (hmax : ∀ x v, g x v ≤ g (-v) v)
    (hM : supMoment k (spaceSup g) = ⊤) :
    Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop := by
  have hc : Continuous (fun v : Vel => g (-v) v) :=
    hg.continuous.comp (continuous_id.neg.prodMk continuous_id)
  have hm : Measurable (fun v => speed k v * g (-v) v) := (speed_measurable k).mul hc.measurable
  have hn : 0 ≤ᵐ[volume] (fun v => speed k v * g (-v) v) :=
    ae_of_all _ fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg v) _) (hg.bound _ _).1
  have hdiv : (∫⁻ v, ENNReal.ofReal (speed k v * g (-v) v)) = ⊤ := by
    by_contra h
    exact ((supMoment_ne_top_iff_integrable_speed k hg.continuous
      (fun x v => (hg.bound x v).1) hmax).mpr
      ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp h)) hM
  have h := hf.frequency_liminf hg
  rw [hdiv, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'] at h
  exact ENNReal.tendsto_ofReal_nhds_top.mp (tendsto_of_le_liminf_of_limsup_le h le_top)

/-- The estimate (1.5) transfers finite initial moments to the solution. -/
theorem future_supMoment_lt_top
    (h : supMoment k (futureSup f) ≤ 2 * supMoment k (spaceSup g))
    (hM : supMoment k (spaceSup g) < ⊤) :
    supMoment k (futureSup f) < ⊤ :=
  h.trans_lt (ENNReal.mul_lt_top (by norm_num) hM)

/-- The equivalence in Remark 3 given the moment estimate (1.5). -/
theorem IsPositiveSolution.frequency_atTop_iff_supMoment (hf : IsPositiveSolution k d g f)
    (hg : AdmissibleDatum k d g)
    (h : supMoment k (futureSup f) ≤ 2 * supMoment k (spaceSup g))
    (hmax : ∀ x v, g x v ≤ g (-v) v) :
    Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop ↔ supMoment k (spaceSup g) = ⊤ := by
  refine ⟨fun ht => ?_, hf.frequency_atTop_of_supMoment hg hmax⟩
  by_contra hM
  exact hf.1.not_frequency_atTop_of_supMoment (future_supMoment_lt_top h (lt_top_iff_ne_top.mpr hM)) ht

end BoltzmannBlowup
