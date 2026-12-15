module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Reflection

/-!
# Combining the two sides of the Gaussian focus

Use $|T-t|$ in the two-sided power and logarithmic bounds on
the mild continuation of Remark 3, `sec:conclude`. A post-focus interval of any positive
length suffices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T D p : ℝ} {f : ℝ → ℝ}

/-- Matching lower and upper comparisons in a punctured neighbourhood
of T. The reference function is evaluated at the absolute time distance. -/
def Both (T : ℝ) (w f : ℝ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[≠] T,
    c * w |T-t| ≤ f t ∧ f t ≤ C * w |T-t|

/-- Decreasing time coordinates for the outgoing side. -/
theorem return_time (T D : ℝ) :
    Tendsto (fun t => D-(t-T)) (𝓝[>] T) (𝓝[<] D) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Continuous (fun t => D-(t-T)) := by fun_prop
    simpa only [sub_self,sub_zero] using (h.tendsto T).mono_left
      (nhdsWithin_le_nhds (s := Ioi T))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact sub_lt_self _ (sub_pos.mpr ht)

private theorem combine {w : ℝ → ℝ}
    (hw : ∀ᶠ t in 𝓝[≠] T, 0 ≤ w |T-t|)
    (hl : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
      c * w |T-t| ≤ f t ∧ f t ≤ C * w |T-t|)
    (hr : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] T,
      c * w |T-t| ≤ f t ∧ f t ≤ C * w |T-t|) : Both T w f := by
  obtain ⟨a,ha,A,hA,hl⟩ := hl
  obtain ⟨b,hb,B,hB,hr⟩ := hr
  refine ⟨min a b,lt_min ha hb,max A B,hA.trans_le (le_max_left _ _),?_⟩
  rw [← nhdsLT_sup_nhdsGT,Filter.eventually_sup] at hw ⊢
  constructor
  · filter_upwards [hw.1,hl] with t ht h
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) ht).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)⟩
  · filter_upwards [hw.2,hr] with t ht h
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) ht).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)⟩

/-- Combine matching power laws on the two sides of the focus. -/
theorem power_both (hl : FocusTrace.Law T p f)
    (hr : FocusTrace.Law D p (fun t => f (T+(D-t)))) : Both T (fun τ => τ^(-p)) f := by
  obtain ⟨_,a,ha,A,hA,hl⟩ := hl
  obtain ⟨_,b,hb,B,hB,hr⟩ := hr
  refine combine (.of_forall (fun t => Real.rpow_nonneg (abs_nonneg _) _))
    ⟨a,ha,A,hA,?_⟩ ⟨b,hb,B,hB,?_⟩
  · filter_upwards [self_mem_nhdsWithin,hl] with t ht h
    rw [abs_of_pos (sub_pos.mpr ht)]
    exact h
  · filter_upwards [self_mem_nhdsWithin,(return_time T D).eventually hr] with t ht h
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht)]
    simpa only [sub_sub_cancel,add_sub_cancel] using h

/-- Both logarithmic transitions have the same orders on either side. -/
theorem log_both {k : ℕ} (hl : LogLaw T k f)
    (hr : LogLaw D k (fun t => f (T+(D-t)))) :
    Both T (fun τ => -Real.log τ) (fun t => |T-t|^k * f t) := by
  obtain ⟨a,ha,A,hA,hl⟩ := hl
  obtain ⟨b,hb,B,hB,hr⟩ := hr
  refine combine ?_ ⟨a,ha,A,hA,?_⟩ ⟨b,hb,B,hB,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds T zero_lt_one)]
      with t ht
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at ht
    exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) ht.le)
  · filter_upwards [self_mem_nhdsWithin,hl] with t ht h
    rw [abs_of_pos (sub_pos.mpr ht)]
    exact h
  · filter_upwards [self_mem_nhdsWithin,(return_time T D).eventually hr] with t ht h
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht)]
    simpa only [sub_sub_cancel,add_sub_cancel] using h

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
