module

public import BoltzmannBlowup.Moment.Line
public import BoltzmannBlowup.Mild.General
public import BoltzmannBlowup.Mild.Continuity

/-!
# The uniform moment estimate in Remark 3

Section 2.9, `rem:schwartz`, (1.5) `eq:moment`. The gain majorant gives
the recurrence for the full time-space supremum of each Picard iterate,
with explicit coefficient 6144 d. The threshold of Theorem 1 makes it
at most one half. Fatou's lemma gives `IsPositiveSolution.supMoment_le`
and `AdmissibleDatum.supMoment_le` for the actual fixed point.
The extended integrals allow infinite initial moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ} {a : Vel → Vel → ℝ} {f : Gas}

/-- A continuous datum from Remark 3 has a measurable spatial supremum. -/
theorem AdmissibleDatum.spaceSup_measurable (ha : AdmissibleDatum k d a) :
    Measurable (spaceSup a) :=
  BoltzmannBlowup.spaceSup_measurable fun x =>
    ha.continuous.comp (show Continuous (fun v : Vel => (x,v)) by fun_prop)

/-- Joint continuity on the half-line makes the future supremum Borel. -/
theorem FutureContinuous.futureSup_measurable (hf : FutureContinuous f) :
    Measurable (futureSup f) := by
  refine BoltzmannBlowup.futureSup_measurable fun t ht x => ?_
  exact hf.comp_continuous (show Continuous (fun v : Vel => (t,x,v)) by fun_prop)
    (fun v => ⟨ht,mem_univ _⟩)

private theorem moment_integrand_measurable (k : Kernel) {F : Vel → ℝ≥0∞}
    (hm : Measurable F) : Measurable (fun v => ENNReal.ofReal (bracket v ^ k.γ) * F v) :=
  Measurable.mul (by unfold bracket; fun_prop) hm

private theorem GasBall.positiveMap_futureSup_le (hf : GasBall k (2 * d) f)
    (hm : Measurable (futureSup f)) (ha : AdmissibleDatum k d a) (v : Vel) :
    ENNReal.ofReal (bracket v ^ k.γ) * futureSup (positiveMap k a f) v ≤
      ENNReal.ofReal (bracket v ^ k.γ) * spaceSup a v +
        32 * ENNReal.ofReal d * ∫⁻ z, momentKernel k (futureSup f) v z ∂collisionMeasure := by
  rw [futureSup, ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [spaceSup, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  have ht : 0 ≤ t.val := t.property
  rw [positiveMap, ite_eq_left ht]
  refine (mul_le_mul_right ENNReal.ofReal_add_le _).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_right ?_ _) (hf.integratedGain_moment_le hm t x v)
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (ha.bound _ _).1
    (hf.attenuation_le_global le_rfl x v))).trans (le_spaceSup a _ v)

/-- The recurrence for Mₙ in §2.9, before using the numerical threshold. -/
theorem GasBall.positiveMap_supMoment_le (hf : GasBall k (2 * d) f)
    (hm : Measurable (futureSup f)) (ha : AdmissibleDatum k d a) :
    supMoment k (futureSup (positiveMap k a f)) ≤
      supMoment k (spaceSup a) + 6144 * ENNReal.ofReal d * supMoment k (futureSup f) := by
  refine (lintegral_mono (hf.positiveMap_futureSup_le hm ha)).trans ?_
  rw [lintegral_add_left (moment_integrand_measurable k ha.spaceSup_measurable),
    lintegral_const_mul _ (momentKernel_average_measurable k hm)]
  refine add_le_add le_rfl ((mul_le_mul_right (lintegral_momentKernel k hm) _).trans_eq ?_)
  ring

private theorem moment_coefficient (hs : d ≤ SmallData.threshold) :
    6144 * ENNReal.ofReal d * 2 ≤ 1 := by
  rw [mul_right_comm, ← ENNReal.ofReal_ofNat 6144, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  norm_num [SmallData.threshold] at hs
  linarith only [hs]

/-- Uniform moment estimate for all iterates of the map `eq:map` of Remark 3. -/
theorem AdmissibleDatum.picard_supMoment_le (ha : AdmissibleDatum k d a)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (n : ℕ) :
    supMoment k (futureSup (picard (positiveMap k a) n)) ≤ 2 * supMoment k (spaceSup a) := by
  induction n with
  | zero => simp [picard, supMoment, futureSup, spaceSup]
  | succ n ih =>
    have hf := positiveMap_picard_ball ha hd hs n
    have hm := (positiveMap_picard_continuous_global ha hd hs n).futureSup_measurable
    refine (hf.positiveMap_supMoment_le hm ha).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_right ih _)).trans ?_
    rw [← mul_assoc, two_mul (supMoment k (spaceSup a))]
    exact add_le_add le_rfl ((mul_le_mul_left (moment_coefficient hs) _).trans_eq (one_mul _))

/-- Fatou for the full supremum. Pointwise convergence at each time and
position is sufficient because each of these values is bounded by the
supremum of the corresponding iterate. -/
theorem supMoment_fatou (k : Kernel) {F : ℕ → Gas}
    (hm : ∀ n, Measurable (futureSup (F n)))
    (hl : ∀ t ≥ 0, ∀ x v, Tendsto (fun n => F n t x v) atTop (𝓝 (f t x v))) :
    supMoment k (futureSup f) ≤ liminf (fun n => supMoment k (futureSup (F n))) atTop := by
  have hfat := lintegral_liminf_le (μ := volume) (u := atTop)
    (f := fun n v => ENNReal.ofReal (bracket v ^ k.γ) * futureSup (F n) v)
    (fun n => moment_integrand_measurable k (hm n))
  refine le_trans (lintegral_mono fun v => ?_) hfat
  rw [futureSup, ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [spaceSup, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (bracket v ^ k.γ))
    (ENNReal.tendsto_ofReal (hl t t.property x v)) (.inr ENNReal.ofReal_ne_top)
  exact h.liminf_eq.symm.trans_le (liminf_le_liminf
    (Eventually.of_forall fun n => mul_le_mul_right (le_futureSup (F n) t.property x v) _))

/-- Remark 3, (1.5) `eq:moment`, for any solution of the positive iteration. -/
theorem IsPositiveSolution.supMoment_le (hf : IsPositiveSolution k d a f)
    (ha : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    supMoment k (futureSup f) ≤ 2 * supMoment k (spaceSup a) := by
  have hl (t : ℝ) (ht : 0 ≤ t) (x v : Vel) :
      Tendsto (fun n => picard (positiveMap k a) n t x v) atTop (𝓝 (f t x v)) :=
    (hf.uniformOn ha hd hs).tendsto_at (x := (t,x,v)) ⟨ht,mem_univ _⟩
  exact (supMoment_fatou k (F := picard (positiveMap k a))
    (fun n => (positiveMap_picard_continuous_global ha hd hs n).futureSup_measurable)
    hl).trans (liminf_le_of_frequently_le' (Eventually.of_forall
      (ha.picard_supMoment_le hd hs)).frequently)

/-- Remark 3, (1.5) `eq:moment`. The solution issued from any admissible
continuous datum has at most twice its initial supremum moment over the
entire future half-line. -/
theorem AdmissibleDatum.supMoment_le (ha : AdmissibleDatum k d a)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    supMoment k (futureSup (solutionFor k a)) ≤ 2 * supMoment k (spaceSup a) :=
  (ha.solution hd hs).supMoment_le ha hd hs

end BoltzmannBlowup
