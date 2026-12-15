module

public import BoltzmannBlowup.Fluid.Conclusion.Stage
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Matching
public import BoltzmannBlowup.Fluid.FocusTrace.Endpoint
public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Cuts

/-!
# What the Gaussian construction retains

Theorem 1, Remarks 2–4. At every selected scale keep the gas, its
actual data in (5.1) (`eq:datum`), the dyadic sequence from (3.3) and the
regular background. The same temperature seed and packets can be used
throughout the sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open BoltzmannBlowup.Fluid.Regular

/-- One of the two singular solutions, retaining comparison on the
longer time interval and the precise exceptional velocity slices. -/
structure Realization (ε T U S d : ℝ) (u w : Field) (b : Bool) (F : Gas) : Prop
    extends Ready ε T S d u F where
  /-- Matching of the entire scaled velocity moment. -/
  matching : Matches ε T w F
  /-- Mild continuation through the prescribed terminal time. -/
  continued : Continued ε T F
  /-- The two choices of density and regularity in (iv). -/
  behaviour : if b then BoundedDensity ε T w F else Concentrates T F
  /-- Divergent spatial maximum moment at time zero. -/
  heavy : Heavy F
  /-- Integrability on the regular slices and divergence at the focus. -/
  origin : FocusTrace.Slices T b F
  /-- The equation, entropy and positive lower bound on the longer interval. -/
  extended : Moments.Trace ε U F ∧ ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ Mild.Solution ε T U B F ∧
    ∀ t ∈ Icc 0 U, ∀ x v, c * thermalTail c v ≤ F t x v

open Parabolic

/-- A single stage of the diagonal, using (3.4) without a spatial truncation.
The compact packet supports in velocity need no modification. -/
structure AtScale (ε T : ℝ) (u w : Field) (ψ : Vel → ℝ) (P : Packets) (n : ℕ)
    (G : ℝ → Gas) : Prop where
  /-- Heat equation and the uniform initial preparation. -/
  preparation : ∃ θ, Thermal.Heat (U T n) (rescaled u n) θ ∧ θ 0 = ψ ∧ 0 < θ T 0 ∧
    ∃ C > (0:ℝ), (2*C+1) * Real.sqrt ε < θ T 0 / 4 ∧
      Thermal.Prepared ε (U T n) C (rescaled u n) θ G
  /-- Background family up to the longer time. -/
  background : Background ε T (U T n) (accuracy n) (rescaled u n) G
  /-- The two actual singular gases, with the exact compensated data,
  the error control and the moment and gradient bounds for all cutoffs. -/
  singular : ∀ b : Bool, ∃ F,
    Realization ε T (U T n) (S T n) (accuracy n) (rescaled u n) w b F ∧
    ∃ a ∈ parameters ε, ∃ δ ∈ Ioo (0:ℝ) (accuracy n), ∃ N ≥ n,
      let H := series ε T P (exponent b) N
      Small ε (S T n) (G a) F ∧ (b = false → a = 0) ∧
      PhasePulse.Data ε T δ (1/512) b H ∧
      (∀ J, PhasePulse.Data ε T δ (1/512) b (segment ε T P (exponent b) N J)) ∧
      UpperCuts ε T (U T n) P b N (G a) F ∧
      ∀ x v, F 0 x v = Thermal.initial ε (rescaled u n 0) ψ a x v +
        Real.exp (T / ε ^ 2) * H 0 x v
  /-- The common regular comparison passes smoothly through the focus. -/
  regular : Ready ε T (S T n) (accuracy n) (rescaled u n) (G 0) ∧ SmoothThrough ε T (G 0)

/-- A common sequence for all three families. Both terminal behaviours
are obtained using the same field approximants on every scale. -/
structure Selection (e : ℕ → ℝ) (T : ℝ) (u w : Field) : Prop where
  /-- Positive Knudsen numbers. -/
  positive : ∀ n, 0 < e n
  /-- Strict monotonicity. -/
  decreasing : StrictAnti e
  /-- Hydrodynamic limit. -/
  limit : Tendsto e atTop (𝓝 0)
  /-- The actual data of all three solutions at every scale. -/
  construction : ∃ ψ, Thermal.Seed ψ ∧ ∃ P, Tracks T w P ∧ Slow P ∧
    ∀ n, ∃ G, AtScale (e n) T u w ψ P n G

end BoltzmannBlowup.Fluid.GaussianPulse
