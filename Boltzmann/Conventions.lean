module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-!
# Conventions for the focusing problem

In §1 (`eq:boltz` (1.1), `eq:data`), position and velocity lie in the same Euclidean
space. The definitions take real parameters as separate arguments, with
`Parameters` collecting their admissibility conditions. We use `N = true`
for the non-cutoff case. The angle law itself is specified separately.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open scoped RealInnerProductSpace

/-- Three-dimensional Euclidean space. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Time, position, velocity, density. -/
abbrev Gas := ℝ → Vel → Vel → ℝ

/-- Numerical assumptions in §1, including the convention for the cutoff. -/
structure Parameters (p γ s : ℝ) (N : Bool) : Prop where
  p_gt : 5 < p
  γ_gt : -3 < γ
  γ_le : γ ≤ 1
  s_nonneg : 0 ≤ s
  s_lt : s < 1
  cutoff : N = false → s = 0

/-- Japanese bracket. -/
def bracket (v : Vel) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Effective kinetic exponent. -/
def d (γ s : ℝ) : ℝ := γ + 2 * s

/-- Highest order of time regularity asserted on the closed slab. -/
def k (p γ s : ℝ) : ℕ := ⌈p - 3 - d γ s⌉₊

/-- Power of the singularity. -/
def alpha (p γ s : ℝ) : ℝ := 3 + d γ s + (k p γ s : ℝ) - p

/-- Extra logarithm for a non-integrable angular law of order zero. -/
def nu (N : Bool) (s : ℝ) : ℕ := if N = true ∧ s = 0 then 1 else 0

/-- Gaussian tilt parameter in `eq:data`. -/
def tilt (p : ℝ) : ℝ := Real.sqrt (8 * ((⌈p⌉₊ : ℝ) + 2))

/-- Spatial decay exponent. -/
def m (p : ℝ) : ℝ := p + 8

/-- Transported coordinate Y. -/
def Y (t : ℝ) (x v : Vel) : Vel := x + (1 - t) • v

/-- Spatial bracket H. -/
def H (t : ℝ) (x v : Vel) : ℝ := bracket (Y t x v)

/-- Envelope W in `eq:data`. -/
def W (p : ℝ) : Gas := fun t x v => bracket v ^ (-p) * H t x v ^ (-m p)

/-- Free profile in `eq:data`, including the linear term in the exponent. -/
def free (p ε : ℝ) : Gas := fun t x v =>
  ε * bracket v ^ (-p) * Real.exp (-‖Y t x v‖ ^ 2 - tilt p * ⟪v, Y t x v⟫ / bracket v)

/-- The analytic initial datum. -/
def datum (p ε : ℝ) (x v : Vel) : ℝ := free p ε 0 x v

/-- Truncation in the final corollary. -/
def truncated (p ε R : ℝ) : Gas := fun t x v =>
  Real.exp (-(bracket v ^ 2) / R ^ 2) * free p ε t x v

/-- Singular rate with power a and logarithmic correction n. -/
def rate (a : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.log (1 / u) ^ n * (if 0 < a then u ^ (-a) else Real.log (1 / u))

/-- Number of time derivatives needed in the bilinear estimate. -/
def ell (p γ s : ℝ) : ℕ := k p γ s - 1

/-- Exponent of the integrable singularity in the characteristic weight. -/
def eta (p γ s : ℝ) : ℝ := if k p γ s = 0 then (1 + alpha p γ s) / 2 else 0

/-- Squaring a bracket recovers the quadratic expression. -/
theorem bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Every bracket is positive. -/
theorem bracket_pos (v : Vel) : 0 < bracket v := by
  unfold bracket
  positivity

/-- A Japanese bracket is bounded below by one. -/
theorem one_le_bracket (v : Vel) : 1 ≤ bracket v := by
  nlinarith [bracket_sq v, bracket_pos v, sq_nonneg ‖v‖]

/-- The bracket controls the norm. -/
theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v := by
  nlinarith [bracket_sq v, bracket_pos v, norm_nonneg v]

/-- Basic upper bound on the order of time regularity. -/
theorem k_le_ceil {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N) :
    k p γ s ≤ ⌈p⌉₊ := by
  apply Nat.ceil_mono
  unfold d
  linarith [hp.γ_gt, hp.s_nonneg]

end Boltzmann
