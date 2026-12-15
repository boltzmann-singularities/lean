module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Both

/-!
# Moment laws on a punctured neighbourhood

Follow the continuation in Remark 3 of `sec:conclude`. Combining
the two time orientations gives one estimate in terms of the absolute
time distance, valid for all sufficiently close nonterminal times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T D d m : ℝ} {F : Gas}

/-- Complete real-order time laws in a punctured neighbourhood of T. -/
structure Across (T d m : ℝ) (F : Gas) : Prop where
  /-- Finiteness at all sufficiently close nonterminal times. -/
  finite : ∀ᶠ t in 𝓝[≠] T, Integrable (weighted m F t)
  /-- A finite terminal moment is continuous with positive value. -/
  bounded : growth d m < 0 → Integrable (weighted m F T) ∧
    ContinuousAt (moment m F) T ∧ 0 < moment m F T
  /-- The nonnegative extended integral criterion. -/
  terminal : 0 ≤ growth d m → (∫⁻ v, ENNReal.ofReal (weighted m F T v)) = ⊤
  /-- Sharp powers on either side, with the same constants. -/
  powers : 0 < growth d m → growth d m ≠ axialPower*24 →
    Both T (fun τ => τ^(-timePower d m)) (moment m F)
  /-- Logarithmic order at the first transition. -/
  first : growth d m = 0 → Both T (fun τ => -Real.log τ) (moment m F)
  /-- Logarithmic correction at the second transition. -/
  second : growth d m = axialPower*24 →
    Both T (fun τ => -Real.log τ) (fun t => |T-t|^24 * moment m F t)

/-- Glue incoming and outgoing moment estimates at T. -/
theorem across (hT : 0 < T) (hD : 0 < D) (hl : OrderLaw T d m F)
    (hr : OrderLaw D d m (backward T D F)) : Across T d m F := by
  have he : moment m (backward T D F) = fun t => moment m F (T+(D-t)) := rfl
  refine ⟨?_,?_,hl.terminal,?_,?_,?_⟩
  · rw [← nhdsLT_sup_nhdsGT,Filter.eventually_sup]
    refine ⟨(eventually_before hT).mono hl.finite,?_⟩
    filter_upwards [(return_time T D).eventually (eventually_before hD)] with t ht
    have h := hr.finite _ ht
    change Integrable (weighted m F (T + (D-(D-(t-T))))) at h
    simpa only [sub_sub_cancel,add_sub_cancel] using h
  · intro hg
    obtain ⟨hi,hc,hp⟩ := hl.bounded hg
    have hx := (hr.bounded hg).2.1
    simp only [he,sub_self,add_zero] at hx
    refine ⟨hi,continuousAt_iff_continuous_left'_right'.mpr ⟨hc,?_⟩,hp⟩
    change Tendsto (moment m F) (𝓝[>] T) (𝓝 (moment m F T))
    simpa only [Function.comp_def,sub_sub_cancel,add_sub_cancel] using
      hx.comp (return_time T D)
  · intro hg hh
    exact power_both (hl.powers hg hh) (D := D) (he ▸ hr.powers hg hh)
  · intro hg
    simpa only [pow_zero,one_mul] using log_both (hl.first hg) (D := D) (he ▸ hr.first hg)
  · intro hg
    exact log_both (hl.second hg) (D := D) (he ▸ hr.second hg)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
