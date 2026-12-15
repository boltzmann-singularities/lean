module

public import BoltzmannBlowup.Fluid.Moments.Results
public import BoltzmannBlowup.Fluid.UniformPerturb.Basic

/-!
# Common constants for the weighted moments of the perturbation

In Section 5, `eq:integrated` applies with one constant for the full
pulse and its finite upper truncations, throughout the given regular
family. `Bounds` keeps this constant explicit. The absolute derivative
density in the paragraph following `eq:control` is estimated using the
pointwise supremum over space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

/-- Density of the absolute value of a spatial derivative. -/
def derivativeMass (F : Gas) (i : Fin 3) (t : ℝ) (x : Vel) : ℝ :=
  ∫ v, |Pulse.dx F i t x v|

/-- Spatial supremum of the derivative density before the focus, extended
by zero outside the half-open time interval. -/
def supremum (T : ℝ) (F : Gas) (i : Fin 3) : ℝ → ℝ :=
  (Ico 0 T).indicator (fun t => ⨆ x, derivativeMass F i t x)

/-- The absolute derivative density has a time-integrable spatial maximum
bound, including measurability of the supremum itself. -/
structure Density (T C : ℝ) (F : Gas) : Prop where
  /-- For every position the velocity integral is absolutely convergent. -/
  local_mass : ∀ i t, t ∈ Ico 0 T → ∀ x, Integrable (Pulse.dx F i t x)
  /-- The true supremum bounds every slice and obeys the time majorant. -/
  bound : ∀ i t, t ∈ Ico 0 T → ∀ x, derivativeMass F i t x ≤ supremum T F i t ∧
    supremum T F i t ≤ C * timeWeight T t
  /-- Measurability on the time axis. -/
  measurable : ∀ i, Measurable (supremum T F i)
  /-- Integrability up to the focus. -/
  integrable : ∀ i, Integrable (supremum T F i)
  /-- A common bound on the integral of the supremum. -/
  total : ∀ i, (∫ t, supremum T F i t) ≤ C

/-- The moment estimates in Section 5 with the constant chosen prior to
the temperature, the pulse and the perturbed solution. -/
structure Bounds (ε T U C : ℝ) (G H F : Gas) : Prop where
  /-- Positivity of the common constant. -/
  pos : 0 < C
  /-- Propagation of the two-moment distance on the closed interval. -/
  gap : ∀ t ∈ Icc 0 U, Bound 2 (F t - G t) (C * phaseNorm 2 (F 0 - G 0))
  /-- Absolute second moment after subtracting the reference gas. -/
  phase : ∀ t ∈ Icc 0 U, Bound 2 (F t - equilibrium) C
  /-- Derivative moments of the gas and of the attenuated pulse. -/
  first : ∀ t ∈ Ico 0 T, ∀ i, Bound (7 / 4) (Pulse.dx F i t) C ∧
    Bound (7 / 4) (Pulse.dx (Mild.pulse ε T H F) i t) C
  /-- All four estimates in (5.5). -/
  integrated : ∀ t ∈ Ico 0 T,
    Bound 2 (Mild.remainder ε T G H F t) C ∧ Bound 2 (G t - equilibrium) C ∧
    ∀ i, Bound (7 / 4) (Pulse.dx (Mild.remainder ε T G H F) i t) C ∧
      Bound (7 / 4) (Pulse.dx G i t) C
  /-- Integrated derivative density with a common constant. -/
  density : Density T C F

variable {ε T U C : ℝ} {G H F : Gas}

/-- The known single-perturbation formulation follows immediately. -/
theorem Bounds.toIntegrated (h : Bounds ε T U C G H F) :
    Integrated T G (Mild.remainder ε T G H F) :=
  ⟨C, h.pos, h.integrated⟩

/-- The supremum of the sum printed in (5.5), with a common upper
bound for the full family. -/
theorem Bounds.sum (h : Bounds ε T U C G H F) (hT : 0 < T) (i : Fin 3) :
    (⨆ t : Ico 0 T,
      phaseNorm (7 / 4) (Pulse.dx (Mild.remainder ε T G H F) i t) +
      phaseNorm (7 / 4) (Pulse.dx G i t) +
      phaseNorm 2 (Mild.remainder ε T G H F t) +
      phaseNorm 2 (G t - equilibrium)) ≤ 4 * C := by
  have : Nonempty (Ico 0 T) := ⟨⟨0, le_rfl, hT⟩⟩
  refine ciSup_le fun t => ?_
  obtain ⟨hr, hg, hd⟩ := h.integrated t t.property
  linarith only [hr.le, hg.le, (hd i).1.le, (hd i).2.le]

end BoltzmannBlowup.Fluid.UniformMoment
