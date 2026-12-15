module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornLaw
public import BoltzmannBlowup.Fluid.LerayFlight.Acoustic

/-!
# The finite-energy weak Navier–Stokes equation

The Leray limit in Remark 4 of `sec:conclude` is first identified
almost everywhere. Integrated solenoidal tests include the initial
value. The gradient on all positive times and the energy inequality
carry the same viscosity as the constitutive identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging
open Pressure (D)

/-- Weak incompressible momentum equation with viscosity two and the sharp energy bound.
The values on exceptional time slices can be fixed by choosing a weakly continuous
representative. -/
structure WeakFlow (u : Field) (G : MatrixField) (f : Vel → Vel) : Prop where
  /-- Initial energy is finite. -/
  initial : MemLp f 2 volume
  /-- Joint measurability. -/
  meas : Measurable (Function.uncurry u)
  /-- Square integrability on every bounded time slab. -/
  mem : ∀ U ≥ 0, MemLp (Function.uncurry u) 2 (slab U)
  /-- Distributional spatial derivative, with a global square bound. -/
  gradient : WeakGradient u G
  /-- Distributional divergence on time slices. -/
  incompressible : ∀ φ, Korn.Kernel φ → ∀ᵐ t ∂volume.restrict (Ici 0),
    (∑ i, ∫ x, u t x i * D i φ x) = 0
  /-- Integrated momentum equation against each smooth compactly supported
  divergence-free spatial field. -/
  momentum : ∀ W : LerayFlight.Probe, (∀ i, Korn.Kernel (W i)) →
    (∀ x, (∑ i, D i (W i) x) = 0) → ∀ᵐ t ∂volume.restrict (Ici 0),
      (∑ j, ∫ x, u t x j * W j x) - (∑ j, ∫ x, f x j * W j x) =
        ∑ j, ∑ i, ∫ z, (u z.1 z.2 j * u z.1 z.2 i - 2 * G i j z) *
          D i (W j) z.2 ∂slab t
  /-- Global energy inequality, including the velocity gradient dissipated up to time t. -/
  energy : ∀ᵐ t ∂volume.restrict (Ici 0), MemLp (u t) 2 volume ∧
    (1/2:ℝ) * (∫ x, ‖u t x‖^2) + 2 * (∫ z, matrixSq G z ∂slab t) ≤
      (1/2:ℝ) * (∫ x, ‖f x‖^2)

end BoltzmannBlowup.Fluid.LerayEntropy
