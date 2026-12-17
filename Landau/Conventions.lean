module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-!
# The Landau–Coulomb focusing profile

Section 1 of *Finite-time singularities with finite energy for the
Landau–Coulomb equation*, (1.2) (`eq:data`) and (1.3) (`eq:profile`).
Positions and velocities belong to the same Euclidean three-space. The
moving coordinate is `y = x + (1 - t) • v`. The letters `B`, `D` and `L`
take scalar arguments, while `bracket` acts on a vector. `P` has unit
amplitude, `datum` includes the amplitude, and `free` transports it.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Landau

/-- Euclidean position or velocity space, equipped with Lebesgue measure. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Space and velocity together, in either coordinate system. -/
abbrev Phase := Vel × Vel

/-- Time-dependent phase space density, with separate arguments. -/
abbrev Gas := ℝ → Vel → Vel → ℝ

/-- Japanese bracket, denoted by R when applied to the velocity. -/
def bracket (v : Vel) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Logarithmic correction, defined for all nonnegative radii. -/
def L (r : ℝ) : ℝ := Real.log (Real.exp 1 + r)

/-- Radial amplitude in (1.2). -/
def B (r : ℝ) : ℝ := 1 / (r ^ 2 * L r ^ (3 / 4 : ℝ))

/-- Reciprocal spatial width in (1.2). -/
def D (r : ℝ) : ℝ := r * L r ^ (1 / 4 : ℝ)

/-- The algebraic localisation factor Φ. -/
def Phi (y : Vel) : ℝ := 1 / (1 + ‖y‖ ^ 2) ^ 5

/-- Unit-amplitude datum in the moving coordinates. -/
def P (y v : Vel) : ℝ :=
  B (bracket v) * Phi (D (bracket v) • y) * Real.exp (1 - bracket y)

/-- Initial datum (1.2) at amplitude ε. -/
def datum (ε : ℝ) (x v : Vel) : ℝ := ε * P (x + v) v

/-- Free transport of the initial datum. -/
def free (ε : ℝ) (t : ℝ) (x v : Vel) : ℝ := ε * P (x + (1 - t) • v) v

/-- The relative profile estimate in Theorem 1, with constant C. -/
def ProfileBound (ε C : ℝ) (f : Gas) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, |f t x v / free ε t x v - 1| ≤
    C * ε * (bracket v) ^ (-(1 / 2 : ℝ))

/-- Weight ζ appearing in the commuted estimates of §2. -/
def zeta (y v : Vel) : ℝ := D (bracket v) / bracket (D (bracket v) • y)

/-- Local derivative cost λ at remaining time s. -/
def lam (s : ℝ) (y v : Vel) : ℝ := 1 + s * zeta y v

/-- Weight for j scaled spatial derivatives in §2. -/
def weight (j : ℕ) (s : ℝ) (y v : Vel) : ℝ := P y v * lam s y v ^ j

/-- Logarithmic loss Λ at positive remaining time s. -/
def Lambda (s : ℝ) : ℝ := Real.log (Real.exp 1 / s)

/-- Remaining time corresponding to the scale M. -/
def scaleTime (m : ℝ) : ℝ := 1 / (m * D m)

/-- The (positive) velocity scale M indexed by remaining time s.
The equation characterising it is proved for s > 0. -/
def M (s : ℝ) : ℝ := Function.invFun (fun m : Set.Ioi (0 : ℝ) => scaleTime m) s |>.val

/-- The corresponding spatial scale ℓ. -/
def ell (s : ℝ) : ℝ := s * M s

/-- Numerical coefficient in (1.5)–(1.6). -/
def k₀ : ℝ := 105 * Real.pi ^ 2 / 32

end Landau
