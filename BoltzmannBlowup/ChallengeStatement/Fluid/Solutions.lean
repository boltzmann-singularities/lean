module

public import BoltzmannBlowup.ChallengeStatement.Statement
public import BoltzmannBlowup.Fluid.Rough.Basic
public import BoltzmannBlowup.Fluid.Uniqueness.Main

/-!
# The gas and its strong trace in the standalone statement

Transfer the two entropy formulas in §5, Theorem 1 (`th:main`) and the
uniqueness assertion in `sec:conclude` to the exact Maxwell collision
integrals with normalized angular measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Registry

open BoltzmannBlowupChallenge

variable {T ε : ℝ} {F G : Gas} {e : ℕ → ℝ} {u : Field} {P : ℕ → Gas}

/-- The trace retains finiteness of every integral and the entropy identity. -/
theorem trace (h : Moments.Trace ε T F) : Incompressible.Trace ε T F := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  exact ⟨⟨C, hC, fun t ht => ⟨(hb t ht).measurable, (hb t ht).integrable, (hb t ht).le⟩⟩,
    h.continuous, h.source, h.flight, h.mild, h.entropy_integrable, h.entropy_continuous,
    h.production_integrable, h.dissipation_integrable, h.identity⟩

/-- A classical solution has the stated material derivative everywhere. -/
theorem solution (h : ClassicalSolution ε T F) : Incompressible.ClassicalSolution ε T F :=
  ⟨h.bounded, h.positive, h.joint, h.smooth, h.collision, h.equation⟩

/-- The statements in (i) and (ii) use the same initial data and velocity. -/
theorem preparation (h : PreparedFamily e T u P) : Incompressible.PreparedFamily e T u P :=
  ⟨fun n => ⟨(h.initial n).positive, (h.initial n).smooth, (h.initial n).bounded,
    (h.initial n).rapid⟩, fun n => solution (h.solution n), fun n => trace (h.trace n),
    h.energy, h.entropy_limit, h.integrable, h.preparation, h.convergence⟩

/-- Continuation preserves the strong trace on a longer time interval. -/
theorem extension (h : Continued ε T F) : Incompressible.Continued ε T F := by
  obtain ⟨U,hU,ht,hp,hk⟩ := h
  exact ⟨U, hU, trace ht, hp, hk⟩

/-- The comparison family is jointly smooth through the terminal time. -/
theorem regular (h : SmoothThrough ε T F) : Incompressible.SmoothThrough ε T F := by
  obtain ⟨U,hU,hs,hc⟩ := h
  exact ⟨U, hU, solution hs, hc⟩

/-- Every competitor from the standalone problem belongs to the uniqueness class. -/
theorem competitor (h : Incompressible.MildData ε T F) : Uniqueness.Admissible ε T F :=
  ⟨h.measurable, h.nonnegative, h.density, h.fluctuation, h.continuous, h.flight, h.mild⟩

/-- Uniqueness on an arbitrary closed time interval from time zero. -/
theorem unique (hf : Incompressible.MildData ε T F) (hg : Incompressible.MildData ε T G)
    (h₀ : Incompressible.Same (F 0) (G 0)) : ∀ t ∈ Icc 0 T, Incompressible.Same (F t) (G t) :=
  Uniqueness.unique (competitor hf) (competitor hg) h₀

end BoltzmannBlowup.Fluid.Registry
