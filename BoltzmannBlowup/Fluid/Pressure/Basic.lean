module

public import BoltzmannBlowup.Fluid.Hydro.Limit

/-!
# Classical Navier–Stokes solutions in all Sobolev orders

The assumption preceding `eq:profile` in §1 is continuity into every
spatial Hᵐ on compact time intervals. We use smooth spatial representatives
and list all coordinate derivatives separately. The pressure in
`ClassicalFlow` has no gauge, time derivative or integrability assumption.
The comparison with the square-integrable gauge in §2 (`eq:NS`) will
be proved for positive lifespans.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open BoltzmannBlowup.Fluid.Regular

/-- Spatially smooth representatives of a path continuous into Hᵐ for every
finite order m. The Hᵐ condition is componentwise and uses the finite list
of all spatial partial derivatives through order m. -/
structure SobolevSlab (S : ℝ) (f : ℝ → Vel → ℝ) : Prop where
  /-- Smoothness at each time, including both endpoints. -/
  smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (f t)
  /-- Each derivative is in L². -/
  mem : ∀ l, ∀ t ∈ Icc 0 S, MemLp (xDeriv l (f t)) 2 volume
  /-- Continuity in the L² norm of each derivative. -/
  limit : ∀ l, ∀ t ∈ Icc 0 S,
    Tendsto (fun r => (eLpNorm (xDeriv l (f r) - xDeriv l (f t)) 2 volume).toReal)
      (𝓝[Icc 0 S] t) (𝓝 0)

/-- Ordinary classical velocity in `eq:NS`. The time derivative is required
only in the open time interval. The datum is attained in every Hᵐ. -/
structure ClassicalFlow (ν T : ℝ) (u : Field) : Prop where
  /-- Time continuity in all spatial Sobolev orders. -/
  velocity : ∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i)
  /-- Compact support of the initial velocity. -/
  compact : HasCompactSupport (u 0)
  /-- Incompressibility. -/
  div : ∀ t ∈ Ico 0 T, ∀ x, ∑ i : Fin 3, xDeriv [i] (component u i t) x = 0
  /-- Classical time differentiability at fixed position. -/
  time : ∀ t ∈ Ioo 0 T, ∀ i x, DifferentiableAt ℝ (fun r => component u i r x) t
  /-- Local continuity of the classical time derivative. -/
  time_cont : ∀ i, ContinuousOn
    (fun z : ℝ × Vel => deriv (fun r => component u i r z.2) z.1) (Ioo 0 T ×ˢ univ)
  /-- The pointwise momentum equation with arbitrary differentiable pressure. -/
  equation : ∃ p : ℝ → Vel → ℝ, ∀ t ∈ Ioo 0 T, Differentiable ℝ (p t) ∧ ∀ x i,
    deriv (fun r => component u i r x) t +
      (∑ j : Fin 3, u t x j * xDeriv [j] (component u i t) x) +
      xDeriv [i] (p t) x =
      ν * ∑ j : Fin 3, xDeriv [j,j] (component u i t) x

variable {ν S T : ℝ} {u : Field} {f : ℝ → Vel → ℝ}

/-- The component estimates of §2 imply the Sobolev condition of §1. -/
theorem HydroComponent.sobolev (h : HydroComponent S f) : SobolevSlab S f :=
  ⟨h.smooth, fun l _ ht => h.memLp_two ht l,
    fun l _ ht => h.sobolev_continuous ht l⟩

namespace Pressure

/-- Scalar spatial and temporal fields used in the pressure construction. -/
abbrev Scalar := ℝ → Vel → ℝ

/-- Spatial coordinate directions in the momentum equation. -/
abbrev Idx := Fin 3

/-- A spatial derivative word at each time. -/
def jet (l : List Idx) (f : Scalar) : Scalar := fun t => xDeriv l (f t)

/-- First spatial derivative in direction i. -/
def dx (i : Idx) (f : Scalar) : Scalar := jet [i] f

/-- The classical time derivative at fixed position. -/
def dt (f : Scalar) : Scalar := fun t x => deriv (fun r => f r x) t

/-- In the interior of a closed slab, the one-sided and ordinary time
derivatives agree. -/
theorem time_eq_dt {t : ℝ} (ht : t ∈ Ioo 0 S) (f : Scalar) (x : Vel) :
    hydroTime S f t x = dt f t x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

end Pressure

end BoltzmannBlowup.Fluid
