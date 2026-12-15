module

public import BoltzmannBlowup.Criterion.Truncation
public import BoltzmannBlowup.Moment.Iteration

/-!
# Applying the moment bound to the actual solutions

In Remark 3 (`rem:schwartz`), (1.5) `eq:moment` rules out the
frequency singularity under extra velocity decay. Conversely,
`AdmissibleDatum.frequency_atTop_iff_supMoment` proves the exact
criterion at a focusing maximum. `AdmissibleDatum.frequency_atTop_iff_logTail`
gives the logarithmic threshold. The frequency in the proof of
(1.6) `eq:truncation` is finite for each cutoff radius and obeys
`truncated_frequency_lower` as the radius tends to infinity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d R : ℝ} {g : Vel → Vel → ℝ}

/-- Bound on the genuine frequency, uniform for all nonnegative times
when the right side of (1.5) is finite. -/
theorem AdmissibleDatum.frequency_of_supMoment (hg : AdmissibleDatum k d g)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hM : supMoment k (spaceSup g) < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v => speed k v * solutionFor k g t 0 v) ∧
      frequency k (solutionFor k g) t ≤ 2 * (supMoment k (spaceSup g)).toReal := by
  have h := hg.supMoment_le hd hs
  have hfin := future_supMoment_lt_top h hM
  obtain ⟨hi, hu⟩ := (hg.solution hd hs).1.frequency_of_supMoment hfin ht
  refine ⟨hi, hu.trans ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) hM).ne h

/-- An extra positive power of velocity decay excludes the first limit
in (1.3) and therefore the simultaneous singularity. -/
theorem AdmissibleDatum.not_frequency_atTop_of_extra_power (hg : AdmissibleDatum k d g)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (h : ∀ x v, g x v ≤ C / bracket v ^ (degree k + η)) :
    ¬ Tendsto (frequency k (solutionFor k g)) (𝓝[<] (1 : ℝ)) atTop :=
  (hg.solution hd hs).1.not_frequency_atTop_of_supMoment
    (future_supMoment_lt_top (hg.supMoment_le hd hs) (supMoment_lt_top_of_extra_power k hη hC h))

/-- The frequency in (1.3) diverges exactly for infinite initial
moment if the spatial supremum is attained on the focusing line. -/
theorem AdmissibleDatum.frequency_atTop_iff_supMoment (hg : AdmissibleDatum k d g)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hmax : ∀ x v, g x v ≤ g (-v) v) :
    Tendsto (frequency k (solutionFor k g)) (𝓝[<] (1 : ℝ)) atTop ↔
      supMoment k (spaceSup g) = ⊤ :=
  (hg.solution hd hs).frequency_atTop_iff_supMoment hg (hg.supMoment_le hd hs) hmax

/-- The logarithmic threshold b = 1 in Remark 3, with eventual comparability. -/
theorem AdmissibleDatum.frequency_atTop_iff_logTail (hg : AdmissibleDatum k d g)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hmax : ∀ x v, g x v ≤ g (-v) v)
    {b : ℝ} (hc : LogTailComparable k g b) :
    Tendsto (frequency k (solutionFor k g)) (𝓝[<] (1 : ℝ)) atTop ↔ b ≤ 1 :=
  (hg.frequency_atTop_iff_supMoment hd hs hmax).trans
    (supMoment_eq_top_iff_logTail k hg.continuous (fun x v => (hg.bound x v).1) hmax hc)

/-- Finiteness of the full supremum moment for a fixed Gaussian truncation. -/
theorem truncated_future_supMoment_lt_top (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (hR : 0 < R) :
    supMoment k (futureSup (solutionFor k (truncatedDatum k d R))) < ⊤ :=
  future_supMoment_lt_top ((admissible_truncatedDatum k hd R).supMoment_le hd hs)
    (truncated_supMoment_lt_top k hd.le hR)

/-- The frequency integral at time one is genuine for every fixed truncation. -/
theorem truncated_frequency_integrable (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (hR : 0 < R) :
    Integrable (fun v => speed k v * solutionFor k (truncatedDatum k d R) 1 0 v) :=
  ((admissible_truncatedDatum k hd R).frequency_of_supMoment hd hs
    (truncated_supMoment_lt_top k hd.le hR) zero_le_one).1

/-- The frequency in the proof of (1.6) grows at least as fast as
ε (log R)^(1−q), with uniform coefficient and threshold. -/
theorem truncated_frequency_lower :
    ∀ᶠ R : ℝ in atTop, ∀ (k : Kernel) {d : ℝ}, 0 < d → d ≤ SmallData.threshold →
      barrierFactor * exp (-2) * (π / 12) * d * log R ^ (1 / 10 : ℝ) ≤
        frequency k (solutionFor k (truncatedDatum k d R)) 1 := by
  filter_upwards [eventually_ge_atTop 2, profile_annulus_lower] with R hR h
  intro k d hd hs
  have hi := truncated_frequency_integrable k hd hs (by linarith only [hR] : 0 < R)
  refine le_trans ?_ (truncated_frequency_annulus k hd hs hR hi)
  have hp := barrier_factor_pos
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (h k) (by positivity : 0 ≤ barrierFactor * exp (-2) * d))

end BoltzmannBlowup
