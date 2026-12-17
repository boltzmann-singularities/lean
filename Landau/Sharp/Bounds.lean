module

public import Landau.Sharp.Upper
public import Landau.Singularity.Statement

/-!
# Matching lower bounds from the origin

At zero velocity the ordinary and material time derivatives agree.
The first asymptotic in `eq:sing` therefore gives the same lower
constant for both suprema. This proves the bounds asserted directly
after Theorem 1.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real
open scoped ContDiff

namespace Landau

open Singularity

variable {ε κ : ℝ} {F : Phase → ℝ}

/-- The derivative diverges in magnitude with the stated scale at the origin. -/
theorem FocusingLaws.origin_lower {f : Gas} (hf : FocusingLaws ε κ f F) (hε : 0 < ε)
    (hκ : 0 < κ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), 16 * π * κ * sharpScale ε t ≤ |partialTime f t 0 0| := by
  have hc : 16 * π * κ * ε ^ 2 < -(-32 * π * κ * ε ^ 2) := by
    linarith only [show 0 < π * κ * ε ^ 2 by positivity]
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, (hf.time.neg.eventually_const_lt hc),
    tendsto_traceScale.eventually_gt_atTop 0] with t ht hneg hpos
  rw [partialTime_eq_deriv ht]
  have h : 16 * π * κ * ε ^ 2 < -deriv (fun r => f r 0 0) t / traceScale t := by
    rw [neg_div]
    exact hneg
  exact (show 16 * π * κ * sharpScale ε t = 16 * π * κ * ε ^ 2 * traceScale t
    by unfold sharpScale traceScale; ring).trans_le
    (((lt_div_iff₀ hpos).mp h).le.trans (neg_le_abs _))

namespace Controlled

variable {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
  (hs : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => physical ε g p.1 p.2.1 p.2.2)
    (Ico 0 1 ×ˢ univ))

include hg hs

/-- The two supremum norms have the common lower constant 16πκ. -/
theorem eventual_derivative_lower (hκ : 0 < κ)
    (hf : FocusingLaws ε κ (physical ε g) F) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ),
      16 * π * κ * sharpScale ε t ≤ phaseSup (partialTime (physical ε g) t) ∧
      16 * π * κ * sharpScale ε t ≤ phaseSup (transportDerivative (physical ε g) t) := by
  filter_upwards [eventually_preFocus, hf.origin_lower hg.pos hκ] with t ht hlower
  obtain ⟨h₁, h₂, _⟩ := hg.derivative_bounded hs ht
  refine ⟨hlower.trans (h₁.le 0 0), le_trans ?_ (h₂.le 0 0)⟩
  rwa [transportDerivative_eq, streaming_zero, add_zero]

/-- The uniform streaming bound and the two-sided sharp time derivative bounds.
Only the first law of `FocusingLaws` is used in the lower estimate. -/
theorem sharp (hκ : 0 < κ) (hf : FocusingLaws ε κ (physical ε g) F) :
    SharpDerivativeBounds ε (6 * mixedConst C 1) (physical ε g) where
  pos := hg.pos
  bounded := fun _ ht => hg.derivative_bounded hs ht
  transport := fun _ ht => hg.streaming_sup ht
  rates := by
    have hc := hg.const_pos 0
    refine ⟨16 * π * κ, 4 * C 0 + 1, by positivity, by positivity, ?_⟩
    filter_upwards [hg.eventual_derivative_lower hs hκ hf,
      hg.eventual_derivative_upper hs] with t hl hu
    exact ⟨hl.1, hu.1, hl.2, hu.2⟩

end Controlled
end Landau
