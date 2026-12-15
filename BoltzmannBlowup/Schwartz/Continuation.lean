module

public import BoltzmannBlowup.Schwartz.ContinuationMaximum
public import BoltzmannBlowup.Schwartz.ContinuationPath

/-!
# Propagation and the critical integral of Remark 3

The last paragraph of `rem:schwartz` invokes the continuation criterion
of Golding, Henderson and Silvestre. For the kernels in (1.1),
`continuation_of_gain` deduces the assertion from the static estimate
`ContinuationGain`. The maximum principle gives a bound uniform in all
times before one, with an explicit exponential factor. The first limit
in (1.3), `eq:sing`, then forces the critical time integral to diverge,
both for the pointwise supremum and for the essential supremum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {f : Gas}

namespace Continuation

/-- Quantitative high-weight estimate up to the potential singularity. -/
theorem propagated_bound (hf : ClassicalBeforeFocus k f)
    (hB : (∫⁻ t in Ico (0 : ℝ) 1, velocityPeak (degree k) (f t)) < ⊤)
    {p C : ℝ} (hC : 0 ≤ C) (hg : GrowthBound k f p C)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (z : Vel × Vel) :
    value p f t z ≤
      Real.exp ((C+1) * (1 + ∫⁻ s in Ico (0 : ℝ) 1, velocityPeak (degree k) (f s)).toReal) *
        majorant p f 0 := by
  have h := weighted_maximum hf hC hg ht z
  rw [discount,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_majorant ..)))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (accumulated_le hf hB ht) (by positivity))

/-- Arbitrarily high polynomial velocity weights propagate uniformly. -/
theorem uniform_peak (hG : ContinuationGain k) (hf : ClassicalBeforeFocus k f)
    (hB : (∫⁻ t in Ico (0 : ℝ) 1, velocityPeak (degree k) (f t)) < ⊤) (p : ℝ) :
    (⨆ t : Ico (0 : ℝ) 1, velocityPeak p (f t)) < ⊤ := by
  obtain ⟨N,hN⟩ := growth_of_gain hG hf
  let n := max N ⌈p⌉₊
  obtain ⟨C,hC,hg⟩ := hN n (le_max_left _ _)
  have hpn : p ≤ ((2*n : ℕ) : ℝ) := (Nat.le_ceil p).trans
    (Nat.cast_le.mpr ((show ⌈p⌉₊ ≤ n from le_max_right _ _).trans (by omega)))
  let M := Real.exp ((C+1) * (1 + ∫⁻ s in Ico (0 : ℝ) 1,
    velocityPeak (degree k) (f s)).toReal) * majorant (↑(2*n : ℕ)) f 0
  refine lt_of_le_of_lt (b := ENNReal.ofReal M) (iSup_le fun t => ?_) ENNReal.ofReal_lt_top
  refine peak_le hf t.property (fun z => ?_)
  have hp := Real.rpow_le_rpow_of_exponent_le (Regular.bracket_one z.2) hpn
  exact (mul_le_mul_of_nonneg_right hp (hf.nonneg t t.property z.1 z.2)).trans
    (propagated_bound hf hB hC hg t.property z)

end Continuation

/-- Phase continuity allows pointwise suprema and essential suprema to
be used interchangeably before the singularity. -/
theorem ClassicalBeforeFocus.peak_eq_sup (hf : ClassicalBeforeFocus k f) (p : ℝ)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : velocityPeak p (f t) = velocitySup p (f t) := by
  apply velocityPeak_eq_velocitySup
  exact hf.continuous.comp_continuous (f := fun z : Vel × Vel => (t,z))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)

/-- For (1.1) the static weighted gain bound implies the continuation
assertion in Remark 3. No smallness or focusing envelope is assumed. -/
theorem continuation_of_gain (hG : ContinuationGain k) (hf : ClassicalBeforeFocus k f)
    (hB : (∫⁻ t in Ico (0 : ℝ) 1, velocityPeak (degree k) (f t)) < ⊤) :
    (∀ p : ℝ, (⨆ t : Ico (0 : ℝ) 1, velocityPeak p (f t)) < ⊤) ∧
    ¬ Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop := by
  have hu := Continuation.uniform_peak hG hf hB
  refine ⟨hu,fun h => ?_⟩
  have hc (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Continuous (Function.uncurry (f t)) :=
    hf.continuous.comp_continuous (f := fun z : Vel × Vel => (t,z))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩)
  have hv := velocitySup_tendsto_of_frequency k zero_lt_one hc h
  have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t,ht,hl⟩ := (ht.and ((tendsto_order.mp hv).1 _ (hu (degree k + 1)))).exists
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
  rw [← hf.peak_eq_sup _ ht'] at hl
  exact hl.not_ge (le_iSup (fun s : Ico (0 : ℝ) 1 => velocityPeak (degree k + 1) (f s)) ⟨t,ht'⟩)

/-- The necessary divergence in Remark 3, in the extended and the real
integral conventions, with the essential supremum of the velocity weight. -/
theorem critical_divergence_of_gain (hG : ContinuationGain k) (hf : ClassicalBeforeFocus k f)
    (h : Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop) :
    (∫⁻ t in Ico (0 : ℝ) 1, velocitySup (degree k) (f t)) = ⊤ ∧
    ¬ IntegrableOn (fun t => (velocitySup (degree k) (f t)).toReal) (Ico (0 : ℝ) 1) := by
  have he : (∫⁻ t in Ico (0 : ℝ) 1, velocitySup (degree k) (f t)) = ⊤ := by
    rw [show (∫⁻ t in Ico (0 : ℝ) 1, velocitySup (degree k) (f t)) =
      (∫⁻ t in Ico (0 : ℝ) 1, velocityPeak (degree k) (f t)) from
        lintegral_congr_ae ((ae_restrict_mem measurableSet_Ico).mono fun t ht =>
          (hf.peak_eq_sup _ ht).symm)]
    exact eq_top_iff.mpr (le_of_not_gt fun hB => (continuation_of_gain hG hf hB).2 h)
  refine ⟨he,fun hi => ?_⟩
  have hn : 0 ≤ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      (fun t => (velocitySup (degree k) (f t)).toReal) :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hm := ofReal_integral_eq_lintegral_ofReal hi.integrable hn
  apply ENNReal.ofReal_ne_top
  refine hm.trans (Eq.trans (lintegral_congr_ae ?_) he)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [← hf.peak_eq_sup _ ht,ENNReal.ofReal_toReal (Continuation.peak_lt_top hf _ ht).ne]

end BoltzmannBlowup
