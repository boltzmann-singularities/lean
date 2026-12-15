module

public import BoltzmannBlowup.Schwartz.ContinuationPeak

/-!
# The integrating factor in the continuation argument

In the last paragraph of `rem:schwartz`, assume finiteness of the
critical time integral. The factor used below is positive, at most one,
and bounded away from zero up to time one. Adding one to the coefficient
of the enlarged supremum will give a strict derivative inequality at any
positive maximum of the weighted solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup.Continuation

/-- Primitive of the enlarged critical supremum. -/
def accumulated (k : Kernel) (f : Gas) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, majorant (degree k) f s

/-- Integrating factor for the weighted value along a characteristic. -/
def discount (k : Kernel) (f : Gas) (C t : ℝ) : ℝ :=
  Real.exp (-((C+1) * accumulated k f t))

variable {k : Kernel} {f : Gas} {t T C : ℝ}

/-- The primitive is bounded by one plus the critical time integral.
The right side is independent of the endpoint t < 1. -/
theorem accumulated_le (hf : ClassicalBeforeFocus k f)
    (hB : (∫⁻ s in Ico (0 : ℝ) 1, velocityPeak (degree k) (f s)) < ⊤)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    accumulated k f t ≤ (1 + ∫⁻ s in Ico (0 : ℝ) 1, velocityPeak (degree k) (f s)).toReal := by
  have hi : IntegrableOn (majorant (degree k) f) (Icc 0 t) :=
    (majorant_continuous hf _ ht).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 t)] majorant (degree k) f :=
    ae_of_all _ fun _ => zero_le_one.trans (one_le_majorant ..)
  rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hB.ne⟩),
    accumulated,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi hn]
  refine le_trans (b := ∫⁻ s in Ico (0 : ℝ) 1, (1 + velocityPeak (degree k) (f s))) ?_ ?_
  · refine (lintegral_mono_set (show Icc 0 t ⊆ Ico (0 : ℝ) 1 from
      fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩)).trans (lintegral_mono fun s => ?_)
    rw [majorant,ENNReal.ofReal_max,ENNReal.ofReal_one]
    exact max_le le_self_add (ENNReal.ofReal_toReal_le.trans le_add_self)
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one]

/-- The integrating factor is one at the initial time. -/
theorem discount_zero (k : Kernel) (f : Gas) (C : ℝ) : discount k f C 0 = 1 := by
  simp [discount,accumulated]

/-- The integrating factor is strictly positive. -/
theorem discount_pos (k : Kernel) (f : Gas) (C t : ℝ) : 0 < discount k f C t :=
  Real.exp_pos _

/-- For nonnegative times the integrating factor is at most one. -/
theorem discount_le_one (k : Kernel) (f : Gas) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    discount k f C t ≤ 1 := by
  have hi : 0 ≤ accumulated k f t :=
    intervalIntegral.integral_nonneg ht (fun _ _ => zero_le_one.trans (one_le_majorant ..))
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hi))

/-- Continuity of the integrating factor including at the initial time. -/
theorem discount_continuous (hf : ClassicalBeforeFocus k f) (C : ℝ) (hT : T ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (discount k f C) (Icc 0 T) := by
  have hi : IntervalIntegrable (majorant (degree k) f) volume 0 T :=
    (majorant_continuous hf _ hT).intervalIntegrable_of_Icc hT.1
  have hc : ContinuousOn (accumulated k f) (Icc 0 T) := by
    unfold accumulated
    simpa only [uIcc_of_le hT.1] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  exact Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := C+1)).mul hc).neg

/-- Time derivative of the integrating factor at any interior time. -/
theorem discount_deriv (hf : ClassicalBeforeFocus k f) (C : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (discount k f C)
      (discount k f C t * -((C+1) * majorant (degree k) f t)) t := by
  obtain ⟨T,htT,hT⟩ := exists_between ht.2
  have hc := majorant_continuous hf (degree k) (show T ∈ Ico (0 : ℝ) 1 from
    ⟨(ht.1.trans htT).le,hT⟩)
  have hi : IntervalIntegrable (majorant (degree k) f) volume 0 t :=
    (majorant_continuous hf _ ⟨ht.1.le,ht.2⟩).intervalIntegrable_of_Icc ht.1.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht.1,htT⟩)
    (hc.continuousAt (Icc_mem_nhds ht.1 htT))
  exact (hd.const_mul (C+1)).neg.exp

end BoltzmannBlowup.Continuation
