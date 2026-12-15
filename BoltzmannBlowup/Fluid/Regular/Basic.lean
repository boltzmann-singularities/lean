module

public import BoltzmannBlowup.Fluid.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Fluctuations of the regular gas

Definitions for §2, `sec:regular` and `eq:approx`. We use the sum of the
two polarisations in the integrand of the collision operator. The
fluctuation equation is written in free transport coordinates. The space
derivatives use words in the three coordinate directions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Regular

/-- Polarised collision integrand after removal of the Maxwellian factors. -/
def gammaTerm (f g : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  sqrtM p.1 * ((QplusTerm f g v p + QplusTerm g f v p) / 2 -
    (f v * g p.1 + g v * f p.1) / 2)

/-- Bilinear collision operator on fluctuations from §2. -/
def Γ (f g : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ p, gammaTerm f g v p ∂collisionMeasure

/-- Iterated coordinate derivatives in three dimensions. -/
def xDeriv : List (Fin 3) → (Vel → ℝ) → Vel → ℝ
  | [], f => f
  | i :: l, f => fun x => fderiv ℝ (xDeriv l f) x (axis i)

/-- Spatial jet of a phase function. -/
def xJet (l : List (Fin 3)) (f : Vel → Vel → ℝ) (x v : Vel) : ℝ :=
  xDeriv l (fun y => f y v) x

/-- Initial fluctuation, indexed by a scalar parameter in the preparation range. -/
structure Prepared (ε : ℝ) (d : Gas) : Prop where
  /-- Parameter dependence at time zero. -/
  cont : ContinuousOn (fun p : ℝ × Phase => d p.1 p.2.1 p.2.2)
    (Icc (-Real.sqrt ε) (Real.sqrt ε) ×ˢ univ)
  /-- Smooth initial fluctuations in phase space. -/
  smooth : ∀ a ∈ Icc (-Real.sqrt ε) (Real.sqrt ε), ContDiff ℝ ∞ (Function.uncurry (d a))
  /-- Rapid phase decay uniform in the parameter. -/
  decay : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc (-Real.sqrt ε) (Real.sqrt ε),
    ∀ z : Phase, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (d a)) z‖ ≤ C
  /-- Uniform lower Maxwellian for the regular data. -/
  lower : ∀ a ∈ Icc (-Real.sqrt ε) (Real.sqrt ε), ∀ x v, M v / 2 ≤ M v + ε * sqrtM v * d a x v

/-- Regular fluctuation on a closed interval, with the spatial bounds used
in the energy estimate. -/
structure Fluctuation (ε S : ℝ) (g : Gas) : Prop where
  /-- Smooth phase slices. -/
  smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (Function.uncurry (g t))
  /-- Joint continuity of every spatial derivative. -/
  xcont : ∀ l, ContinuousOn (fun p : ℝ × Phase => xJet l (g p.1) p.2.1 p.2.2)
    (Icc 0 S ×ˢ univ)
  /-- Uniform phase decay for the energy calculation. -/
  decay : ∀ (l : List (Fin 3)) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S,
    ∀ z : Phase, (1 + ‖z‖) ^ k * |xJet l (g t) z.1 z.2| ≤ C
  /-- The fluctuation equation along a free line. -/
  flow : ∀ t ∈ Icc 0 S, ∀ y v, HasDerivWithinAt (fun s => g s (freeX ε s y v) v)
    (ε⁻¹ * Γ (g t (freeX ε t y v)) (g t (freeX ε t y v)) v +
      2 * ε⁻¹ ^ 2 * Γ sqrtM (g t (freeX ε t y v)) v) (Icc 0 S) t

end BoltzmannBlowup.Fluid.Regular
