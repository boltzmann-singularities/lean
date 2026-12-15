module

public import BoltzmannBlowup.Singularity.Mechanism
public import BoltzmannBlowup.Singularity.Envelope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Pointwise conclusions of Theorem 1

The free-transport test is unconditional for each d > 0. The nonlinear
result takes the two barriers of `eq:bounds` at the origin and the equation there
with a uniformly bounded gain. The estimate in `Collision.OriginBound`
and the fixed point identity supply these hypotheses in `Singularity.Nonlinear`.

Main declarations `free_frequency_atTop`, `no_C1_trace` and `breakdown_of_estimates`.
-/

@[expose] public section
open Filter MeasureTheory Topology Set

namespace BoltzmannBlowup

/-- For the actual data `eq:datum` the freely transported gas has the divergent
frequency in `eq:sing`, even though its frequency is finite before time one. -/
theorem free_frequency_atTop (k : Kernel) {d : ℝ} (hd : 0 < d) :
    Tendsto (frequency k (free k d)) (𝓝[<] 1) atTop := by
  refine frequency_atTop k (free k d) hd (show (0 : ℝ) < 1 from zero_lt_one) ?_ ?_
  · exact Eventually.of_forall fun t w => by simp
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact free_integrable k hd ht

/-- There is no continuously differentiable extension of the time trace
across the focus. The extension may differ away from the endpoint. -/
theorem no_C1_trace {k : Kernel} {f : Gas} (h : PointwiseBreakdown k f) :
    ¬ ∃ (u : ℝ → ℝ) (a : ℝ), a < 1 ∧ ContDiff ℝ 1 u ∧
      EqOn u (fun t => f t 0 0) (Ioo a 1) := by
  rintro ⟨u, a, ha, hu, he⟩
  have hcont : Tendsto (deriv u) (𝓝[<] 1) (𝓝 (deriv u 1)) :=
    hu.continuous_deriv_one.continuousWithinAt
  have hl := hcont.eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))
  have hr := h.2.eventually (eventually_le_atBot (deriv u 1 - 1))
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo a 1 := Ioo_mem_nhdsLT ha
  obtain ⟨t, ht, hlt, hle⟩ := (hin.and (hl.and hr)).exists
  have eq : u =ᶠ[𝓝 t] (fun s => f s 0 0) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs => he hs
  exact (not_lt_of_ge hle) (eq.deriv_eq ▸ hlt)

/-- Nonlinear part of `eq:sing` reduced to the pointwise estimates of §2.
Here gain is the value of Q⁺ at x = v = 0. The constant c can be exp(-Cd).
No estimate is required at or after t = 1. -/
theorem breakdown_of_estimates (k : Kernel) (f : Gas) (gain : ℝ → ℝ)
    {d c M : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      Measurable (f t 0) ∧
      (∀ w, c * free k d t 0 w ≤ f t 0 w) ∧
      (∀ w, f t 0 w ≤ 2 * d * profile k w * Real.exp (-(‖(1 - t) • w‖ ^ 2))) ∧
      gain t ≤ M ∧
      HasDerivAt (fun s => f s 0 0) (gain t - f t 0 0 * frequency k f t) t) :
    PointwiseBreakdown k f := by
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  refine pointwiseBreakdown_holds k f (M := M) hd hc ?_ ?_ ?_
  · exact hin.mono fun t ht => (h t ht).2.1
  · filter_upwards [hin] with t ht
    obtain ⟨hm, hl, hu, -, -⟩ := h t ht
    exact integrable_of_envelope k f hd ht.2 hm
      (fun w => (mul_pos hc (datum_pos hd k (0 - t • w) w)).le.trans (hl w)) hu
  · filter_upwards [hin] with t ht
    obtain ⟨-, -, -, hb, he⟩ := h t ht
    rw [he.deriv]
    linarith only [hb]

end BoltzmannBlowup
