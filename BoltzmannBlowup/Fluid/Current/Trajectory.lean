module

public import BoltzmannBlowup.Fluid.LerayEntropy.Flow
public import BoltzmannBlowup.Fluid.Hydro.Scale

/-!
# The Leray trajectory of Remark 4

In `sec:conclude` the global weak velocity can be chosen to agree
with the classical flow at every time strictly before the terminal
time. The velocity is weakly continuous across the terminal time,
and the energy inequality and integrated equations hold everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging
open Pressure (D)

/-- A weakly continuous representative of the fluid limit, including its trace at all
times. Here `u` is the limit obtained on space-time slabs, `w` the representative and
`f` the prescribed trajectory up to the terminal time `T`. -/
structure LerayRepresentative (u w : Field) (G : MatrixField) (f : Field) (T : ℝ) : Prop where
  /-- The representative has the same space-time values up to negligible sets. -/
  slice : ∀ᵐ t ∂volume.restrict (Ici 0), w t =ᵐ[volume] u t
  /-- Agreement on the whole classical interval, including the initial value. -/
  agreement : ∀ t ∈ Ico 0 T, w t = f t
  /-- Strong attainment of the prescribed initial velocity in spatial L². -/
  strong_initial : Tendsto (fun t => (eLpNorm (w t - f 0) 2 volume).toReal)
    (𝓝[≥] 0) (𝓝 0)
  /-- Continuity when paired with any spatial L² test field. -/
  weak : ∀ φ : Vel → Vel, MemLp φ 2 volume →
    ContinuousOn (fun t => ∫ x, ⟪w t x, φ x⟫) (Ici 0)
  /-- The full kinetic energy inequality from zero holds at every time. -/
  energy : ∀ t ≥ 0, MemLp (w t) 2 volume ∧
    (1/2:ℝ) * (∫ x, ‖w t x‖^2) + 2 * (∫ z, matrixSq G z ∂slab t) ≤
      (1/2:ℝ) * (∫ x, ‖f 0 x‖^2)
  /-- The replacement preserves joint measurability, weak gradient, and weak equations. -/
  flow : WeakFlow w G (f 0)
  /-- Incompressibility holds at every time. -/
  incompressible : ∀ φ, Korn.Kernel φ → ∀ t ≥ 0, (∑ i, ∫ x, w t x i * D i φ x) = 0
  /-- The integrated momentum equation holds at every time. -/
  momentum : ∀ W : LerayFlight.Probe, (∀ i, Korn.Kernel (W i)) →
    (∀ x, (∑ i, D i (W i) x) = 0) → ∀ t ≥ 0,
      (∑ j, ∫ x, w t x j * W j x) - (∑ j, ∫ x, f 0 x j * W j x) =
        ∑ j, ∑ i, ∫ z, (w z.1 z.2 j * w z.1 z.2 i - 2 * G i j z) *
          D i (W j) z.2 ∂slab t

end BoltzmannBlowup.Fluid.LerayEntropy
