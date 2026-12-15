module

public import BoltzmannBlowup.Fluid.LerayFlight.FlightBox

/-!
# Uniform continuity of square-root fluctuations along short flights

For Remark 4 of `sec:conclude`, the renormalised equation and the
scaled entropy inequality imply the L² short-flight condition used
in velocity averaging. No uniform positive lower bound on the Knudsen
numbers or pointwise bound on the solutions is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open LerayFlight

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C : ℝ}

/-- On every bounded time-position-velocity box, translations along
short flights have small L² increments uniformly in the sequence. -/
theorem Family.short (h : Family e F C) :
    LerayAveraging.Short e (fun i => fluct (e i) (F i)) := by
  intro U R δ hU hR hδ
  obtain ⟨E,he⟩ := h.small.bddAbove_range
  have hE : 0 < E := (h.positive 0).trans_le (he (mem_range_self 0))
  have hC := h.nonneg
  let η := δ / (2*U*C+1)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : U*(2*η*C) < δ := by
    have heq : η * (2*U*C+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [hη,heq]
  let κ := min (η/12) 1
  have hκ : 0 < κ := by unfold κ; positivity
  have hk : κ ≤ 1 := min_le_right _ _
  have hl : 12*κ ≤ η := by linarith only [show κ ≤ η/12 from min_le_left _ _]
  obtain ⟨B,hB,hb⟩ := endpoints hκ hl
  obtain ⟨K,hK,hh⟩ := force_estimate hR.le hκ hB hE
  let f (s : ℝ) := U*(2*η*C) + 6*K*s * (C + (U+E)*(ballSize R*C))
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < δ := by simpa [f] using hsmall
  have hs : ∀ᶠ s in 𝓝[≥] (0 : ℝ), f s < δ :=
    hf.continuousWithinAt.eventually (gt_mem_nhds h₀)
  filter_upwards [Icc_mem_nhdsGE zero_lt_one,hs] with s hseg hs' n
  exact (box_bound h n hU.le hR.le hseg (he (mem_range_self n))
    hη hB hK hκ hk hb hh).trans hs'.le

end BoltzmannBlowup.Fluid.LerayEntropy
