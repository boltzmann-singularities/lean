module

public import BoltzmannBlowup.ChallengeStatement.Statement
public import BoltzmannBlowup.RemarkThree

/-!
# The general solution operator in the standalone statement

For Remark 3 (`rem:schwartz`), `schwartz_statement` uses the same
positive Picard limit in (1.5) and (1.6), including the special case
of (1.2). `globalMild_of_fixed` records time integrability separately
for both collision terms, even for data whose frequency diverges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology BoltzmannBlowupChallenge

namespace BoltzmannBlowup

variable {k : Kernel} {d C c R₀ : ℝ} {g : Vel → Vel → ℝ} {f : Gas}

/-- Every positive fixed point with admissible data solves the global mild equation. -/
theorem globalMild_of_fixed (ha : AdmissibleDatum k d g) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (hf : IsPositiveSolution k d g f) :
    GlobalMild k.γ d g f := by
  refine ⟨hf.1.1,hf.continuousOn ha hd hs,fun t _ => hf.1.2 t,
    fun t _ hn x v => ⟨hf.1.gain_integrable t x v,hf.1.loss_integrable hn x v⟩,?_⟩
  intro T _ y v
  refine ⟨?_,?_,fun _ ht => hf.equation_initial ht.1 y v⟩
  · change IntegrableOn (fun s => gain k f f s (y + s • v) v) (Icc 0 T)
    simpa only [flight_characteristic] using hf.1.gain_line_integrable_on T T (y + T • v) v
  · change IntegrableOn (fun s => f s (y + s • v) v * loss k f s (y + s • v) v) (Icc 0 T)
    simpa only [flight_characteristic] using hf.1.loss_product_integrable_on T T (y + T • v) v

/-- The solution operator for Remark 3 is witnessed by the pointwise Picard limit.
The mild solution for the analytic datum is definitionally the same representative. -/
theorem schwartz_statement (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hr : RemarkThree k d C c R₀) :
    SchwartzConclusion k.γ d C c R₀ (focused k d) := by
  refine ⟨solutionFor k,rfl,?_,?_,hr.rate,hr.local_loss⟩
  · intro a ha
    have h : AdmissibleDatum k d a := ⟨ha.1,ha.2⟩
    refine ⟨globalMild_of_fixed h hd hs (hr.solution a h),hr.moment a h,
      fun hm _ ht => h.frequency_of_supMoment hd hs hm ht,hr.extra a h,
      fun hmax => ⟨hr.criterion a h hmax, hr.logarithmic a h hmax⟩,?_⟩
    intro hsch
    have hsm := hr.schwartz a h hsch
    exact ⟨hsm.smooth,hsm.collision,hsm.equation⟩
  · intro R hR
    obtain ⟨ha,hg,hi,hb⟩ := hr.cutoff R hR
    exact ⟨⟨ha.continuous,ha.bound⟩,hg,hi,hb⟩

end BoltzmannBlowup
