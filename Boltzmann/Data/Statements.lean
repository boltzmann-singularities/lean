module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Phase moments and Sobolev norms

These definitions implement the conventions of Theorem 1 (`theo:main` (i)–(ii))
and the final corollary on the whole closed time interval. As in the earlier
focusing formalisation (branch `focusing`, `Challenge.lean`), the Fourier
transform uses Mathlib's character with 2π and is computed successively in the two
Euclidean variables. We require integrability of densities so that the classical
Fourier integral applies.

The key definitions are `moment`, `phaseTransform`, `MemSobolev`,
`ContinuousSobolev` and `phaseNorm`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set MeasureTheory Filter Topology
open scoped FourierTransform

/-- Total moment of a real observable of velocity, integrating over all phase space. -/
def moment (ψ : Vel → ℝ) (f : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, ψ z.2 * f t z.1 z.2

/-- Fourier transform in position followed by Fourier transform in velocity. -/
def phaseTransform (g : Vel × Vel → ℝ) (p : Vel × Vel) : ℂ :=
  𝓕 (fun v => 𝓕 (fun x => (g (x, v) : ℂ)) p.1) p.2

/-- Weight in the squared inhomogeneous Sobolev norm. -/
def normWeight (a : ℝ) (p : Vel × Vel) : ℝ :=
  (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ a

/-- Phase-space Sobolev membership for finite-mass densities. -/
def MemSobolev (a : ℝ) (g : Vel × Vel → ℝ) : Prop :=
  Integrable g ∧ MemLp g 2 ∧ Integrable (fun p => normWeight a p * ‖phaseTransform g p‖ ^ 2)

/-- Continuity in the Sobolev norm on the closed slab, expressed via squared distances. -/
def ContinuousSobolev (a : ℝ) (f : Gas) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 2, MemSobolev a (fun z => f t z.1 z.2)) ∧
  ∀ t ∈ Icc (0 : ℝ) 2, Tendsto (fun u => ∫ p, normWeight a p *
    ‖phaseTransform (fun z => f u z.1 z.2) p - phaseTransform (fun z => f t z.1 z.2) p‖ ^ 2)
      (𝓝[Icc 0 2] t) (𝓝 0)

/-- Inhomogeneous phase Sobolev norm on functions satisfying `MemSobolev`. -/
def phaseNorm (a : ℝ) (g : Vel × Vel → ℝ) : ℝ :=
  Real.sqrt (∫ p, normWeight a p * ‖phaseTransform g p‖ ^ 2)

end Boltzmann
