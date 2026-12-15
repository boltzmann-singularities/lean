module

public import BoltzmannBlowup.Fluid.Renormalized.Basic
public import BoltzmannBlowup.Fluid.Energy.Collision

/-!
# Square-root fluctuations and the Leray energy estimate

For the energy-matched situation of Remark 4, `sec:conclude`, we
absorb the Gaussian reference weights into both unknowns. The function
`fluct` is the fluctuation in (2.20) of GSR multiplied by √M. The
collision rate `rate` is the difference in (2.21) multiplied by the
square roots at both incoming velocities. Both unknowns therefore use
ordinary, unweighted L² in `Convergence`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

/-- Velocity pair with the scattering direction. -/
abbrev Pair := Vel × CollisionSpace

/-- A time-dependent real function of position and collision variables. -/
abbrev Rate := ℝ → Vel → Pair → ℝ

/-- The space of time, position and either velocity or a collision pair. -/
abbrev Space (X : Type*) := ℝ × Vel × X

/-- The square-root fluctuation relative to the global Maxwellian. -/
def fluct (ε : ℝ) (F : Gas) : Gas := fun t x v =>
  (Real.sqrt (F t x v) - sqrtM v) / ε

/-- Difference of square roots of the outgoing and incoming products,
divided by the square of the Knudsen number. -/
def rate (ε : ℝ) (F : Gas) : Rate := fun t x p =>
  (Real.sqrt (QplusTerm (F t x) (F t x) p.1 p.2) -
    Real.sqrt (F t x p.1 * F t x p.2.1)) / ε^2

variable {X : Type*}

/-- The uncurried form of a time-dependent density. -/
def flatten (f : ℝ → Vel → X → ℝ) (z : Space X) := f z.1 z.2.1 z.2.2

variable [MeasurableSpace X]

/-- All positions and velocities on a bounded time interval. -/
abbrev window (μ : Measure X) (U : ℝ) :=
  (volume.restrict (Icc 0 U)).prod ((volume : Measure Vel).prod μ)

/-- Weak L² convergence stated for representatives and arbitrary square-integrable tests. -/
structure Weak (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop where
  /-- Square integrability for the sequence. -/
  seq : ∀ n, MemLp (f n) 2 μ
  /-- Square integrability for the proposed limit. -/
  limit : MemLp g 2 μ
  /-- Convergence against every square-integrable test. -/
  test : ∀ ψ : X → ℝ, MemLp ψ 2 μ →
    Tendsto (fun n => ∫ z, f n z * ψ z ∂μ) atTop (𝓝 (∫ z, g z * ψ z ∂μ))

/-- Simultaneous weak convergence on every finite time window. -/
structure Convergence (e : ℕ → ℝ) (F : ℕ → Gas) (h : Gas) (q : Rate) : Prop where
  /-- Jointly measurable representative of the square-root fluctuation. -/
  hmeas : Measurable (flatten h)
  /-- Jointly measurable representative of the rate. -/
  qmeas : Measurable (flatten q)
  /-- The limit of the square-root fluctuation. -/
  phase : ∀ U ≥ 0, Weak (window volume U) (fun i => flatten (fluct (e i) (F i))) (flatten h)
  /-- The limit of the square-root collision difference. -/
  pair : ∀ U ≥ 0, Weak (window Energy.collisionVolume U)
    (fun i => flatten (rate (e i) (F i))) (flatten q)

/-- The hypotheses for compactness in GSR Proposition 2.3. -/
structure Family (e : ℕ → ℝ) (F : ℕ → Gas) (C : ℝ) : Prop where
  /-- Global renormalised solutions with entropy inequality. -/
  solution : ∀ n, Renormalized.Global (e n) 0 (F n)
  /-- Incompressible scaling. -/
  small : Tendsto e atTop (𝓝 0)
  /-- Uniform bound at the initial time. -/
  entropy : ∀ n, Fluid.entropy (F n 0) ≤ C * (e n)^2

end BoltzmannBlowup.Fluid.LerayEntropy
