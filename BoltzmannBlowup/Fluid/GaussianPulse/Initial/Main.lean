module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Ordinary
public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Three
public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Rapid

/-!
# Simultaneous initial estimates for the Gaussian construction

Sections 3.4 and 5.2, `eq:pulse` (3.4), `eq:data` (3.6) and `eq:datum`
(5.1). The theorem `eventually_initial_bounds` combines smoothness,
velocity decay, global boundedness through order three and the uniform
ordinary phase derivative bounds on finite segments and the full tail.
The index is independent of the density choice and of the order.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

/-- Initial regularity for the full population and every upper cutoff. -/
structure InitialBounds (ε T : ℝ) (H : Gas) (J : ℕ → Gas) : Prop where
  /-- Ordinary bound uniform in the truncation length. -/
  ordinary : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x v,
    ‖iteratedFDeriv ℝ m (Function.uncurry (J j 0)) (x,v)‖ ≤
      C * bracket x ^ m * narrow ε T decayP 0 x v
  /-- The untruncated population obeys the same ordinary estimate. -/
  series_ordinary : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
    ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) (x,v)‖ ≤
      C * bracket x ^ m * narrow ε T decayP 0 x v
  /-- The finite segments are rapidly decreasing in velocity globally. -/
  rapid : ∀ j, Classical.Rapid (Function.uncurry (J j 0))
  /-- The full initial population is smooth in phase space. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry (H 0))
  /-- Initial boundedness through order three. -/
  bounded_three : ∀ m : ℕ, m ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ z, ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) z‖ ≤ C
  /-- Rapid decay for all derivatives on bounded position sets. -/
  local_rapid : ∀ m k : ℕ, ∀ R : ℝ, ∃ C : ℝ, ∀ x v : Vel, ‖x‖ ≤ R →
    bracket v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) (x,v)‖ ≤ C

variable {ε T d : ℝ} {S : Packets} {N : ℕ}

/-- The two threshold conditions suffice for all derivative orders. -/
theorem InitialEstimates.Ready.initial (hn : InitialEstimates.Ready ε S N)
    (hε : 0 < ε) (hT : 0 < T) (hd : d ∈ Icc (-(1:ℝ)/256) (1/128)) :
    InitialBounds ε T (series ε T S d N) (segment ε T S d N) := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  refine ⟨?_,?_,fun j => InitialEstimates.segment_rapid hε hd.2 hn.valid j ht,
    hn.valid.series_smooth hε T d 0,?_,InitialEstimates.initial_rapid hε hT hd.2 hn.valid⟩
  · intro m
    obtain ⟨C,hC,hc⟩ := InitialEstimates.ordinary_rate hε hT hd hn m
    exact ⟨C,hC,fun j x v => (hc x v).2 j⟩
  · intro m
    obtain ⟨C,hC,hc⟩ := InitialEstimates.ordinary_rate hε hT hd hn m
    exact ⟨C,hC,fun x v => (hc x v).1⟩
  · intro m hm
    obtain ⟨C,hC,hc⟩ := InitialEstimates.three_rate S hε T m hm
    exact ⟨C*tail N,mul_nonneg hC.le (tail_nonneg _),
      fun p => (hc d hd N hn.valid 0 ht p).1⟩

/-- The same threshold works for every exponent in the printed range
and all derivative orders. The uniform growth condition built into the
packet sequence suffices. -/
theorem eventually_initial_bounds (S : Packets) (hε : 0 < ε) (hT : 0 < T) :
    ∀ᶠ N in atTop, ∀ d ∈ Icc (-(1:ℝ)/256) (1/128),
      InitialBounds ε T (series ε T S d N) (segment ε T S d N) :=
  (InitialEstimates.eventually_ready S hε).mono fun _ hn _ hd => hn.initial hε hT hd

/-- Initial estimates for the actual Gaussian population on either branch. -/
theorem initial_bounds (_hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) :
    ∀ᶠ N in atTop,
      InitialBounds ε T (series ε T S (exponent b) N) (segment ε T S (exponent b) N) :=
  (eventually_initial_bounds S hε hT).mono fun _ hn =>
    hn (exponent b) ⟨exponent_lower b,exponent_upper b⟩

end BoltzmannBlowup.Fluid.GaussianPulse
