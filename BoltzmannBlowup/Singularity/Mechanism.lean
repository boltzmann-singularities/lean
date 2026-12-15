module

public import BoltzmannBlowup.Conventions
public import BoltzmannBlowup.Singularity.Fatou
public import BoltzmannBlowup.Singularity.Shells
public import BoltzmannBlowup.Singularity.TailBound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Ring

/-!
# The pointwise breakdown in Theorem 1

Equation `eq:sing` from the lower half of `eq:bounds`, finite loss before time one,
and an upper bound on the gain in `eq:boltzmann` at the origin. The Picard limit discharges
these hypotheses in `Singularity.Nonlinear`.
The velocity integral is over all of Euclidean three-space.

Main declarations `speed_nonneg`, `frequency_atTop` and `pointwiseBreakdown_holds`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology

namespace BoltzmannBlowup

/-- Critical tail at the focus. The limiting weighted profile is not integrable. -/
theorem critical_tail (k : Kernel) : ¬ Integrable (fun w => speed k w * profile k w) := by
  obtain ⟨c, hc, hs⟩ := shell_lower k
  exact not_integrable_of_shell_lower hc hs

/-- The free concentration of §1.1 makes the frequency integral divergent
on the focusing slice for every positive amplitude in (1.2). -/
theorem free_nonintegrable_at_focus (k : Kernel) {d : ℝ} (hd : 0 < d) :
    ¬ Integrable (fun w => speed k w * free k d 1 0 w) := by
  intro hi
  apply critical_tail k
  have he : (fun w => d⁻¹ * (speed k w * free k d 1 0 w)) =
      (fun w => speed k w * profile k w) := by
    funext w
    rw [free_at_one, mul_left_comm (speed k w) d, inv_mul_cancel_left₀ hd.ne']
  rw [← he]
  exact hi.const_mul _

/-- The speed multiplier in `eq:boltzmann` is nonnegative for every admissible kernel. -/
theorem speed_nonneg (k : Kernel) (w : Vel) : 0 ≤ speed k w := by
  exact Real.rpow_nonneg (norm_nonneg w) _

/-- The lower half of `eq:bounds`, restricted to the spatial origin. The single
constant c must work for all velocities and all times sufficiently near 1. -/
def LowerBarrier (k : Kernel) (d c : ℝ) (f : Gas) : Prop :=
  ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ w, c * free k d t 0 w ≤ f t 0 w

/-- The frequency integral must be genuine at each time near the focus. -/
def FiniteLoss (k : Kernel) (f : Gas) : Prop :=
  ∀ᶠ t in 𝓝[<] (1 : ℝ), Integrable (fun w => speed k w * f t 0 w)

/-- The first limit in `eq:sing`, by Fatou on the freely transported lower barrier. -/
theorem frequency_atTop (k : Kernel) (f : Gas) {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hl : LowerBarrier k d c f) (hi : FiniteLoss k f) :
    Tendsto (frequency k f) (𝓝[<] 1) atTop := by
  let g : Vel → ℝ := fun w => speed k w * (c * (d * profile k w))
  let G : ℝ → Vel → ℝ := fun t w => speed k w * (c * free k d t 0 w)
  have hm (t : ℝ) : Measurable (G t) := by
    unfold G speed free datum profile width bracket
    fun_prop
  have h₁ : G 1 = g := by ext w; simp [G, g, free_at_one]
  have hn (t : ℝ) (w : Vel) : 0 ≤ G t w :=
    mul_nonneg (speed_nonneg k w) (mul_pos hc (datum_pos hd k _ _)).le
  have hdiv : ¬ Integrable g := by
    intro hint
    apply critical_tail k
    have heq : (fun w => (c * d)⁻¹ * g w) = (fun w => speed k w * profile k w) := by
      funext w
      unfold g
      rw [show speed k w * (c * (d * profile k w)) = c * d * (speed k w * profile k w) by ring,
        inv_mul_cancel_left₀ (mul_pos hc hd).ne']
    rw [← heq]
    exact hint.const_mul _
  refine integral_atTop_of_barrier (μ := volume) (F := fun t w => speed k w * f t 0 w)
    (G := G) (g := g) ?_ ?_ hdiv (fun t => (hm t).aemeasurable) ?_ ?_
  · rw [← h₁]
    exact (hm 1).aestronglyMeasurable
  · rw [← h₁]
    exact Eventually.of_forall (hn 1)
  · intro w
    have hcont : Continuous (fun t => G t w) := by unfold G free datum; fun_prop
    rw [← h₁]
    exact hcont.continuousWithinAt
  · filter_upwards [hi, hl] with t ht h
    exact ⟨ht, fun w => ⟨hn t w, mul_le_mul_of_nonneg_left (h w) (speed_nonneg k w)⟩⟩

/-- Both one-sided limits in `eq:sing`. The derivative is that of the stationary
trace, and therefore equals the partial time derivative at x = v = 0. -/
def PointwiseBreakdown (k : Kernel) (f : Gas) : Prop :=
  Tendsto (frequency k f) (𝓝[<] 1) atTop ∧
  Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] (1 : ℝ)) atBot

/-- Theorem 1, equation `eq:sing`, conditional on the pre-focus estimates.
The last premise is the equation at the origin with a bounded gain term.
There is no spatial transport contribution at zero velocity. -/
theorem pointwiseBreakdown_holds (k : Kernel) (f : Gas) {d c M : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hl : LowerBarrier k d c f) (hi : FiniteLoss k f)
    (hgain : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      deriv (fun s => f s 0 0) t ≤ M - f t 0 0 * frequency k f t) :
    PointwiseBreakdown k f := by
  have hν := frequency_atTop k f hd hc hl hi
  refine ⟨hν, tendsto_atBot.2 fun b => ?_⟩
  let a := c * (d * profile k 0)
  have ha : 0 < a := mul_pos hc (mul_pos hd (profile_pos k 0))
  filter_upwards [hl, hgain, hν.eventually (eventually_ge_atTop 0),
    hν.eventually (eventually_ge_atTop ((M - b) / a))] with t h hQ h0 hb
  have hf : a ≤ f t 0 0 := by simpa [a, free_zero] using h 0
  have hmul := mul_le_mul_of_nonneg_right hf h0
  have hlarge := (div_le_iff₀ ha).mp hb
  linarith only [hmul, hlarge, hQ]

end BoltzmannBlowup
