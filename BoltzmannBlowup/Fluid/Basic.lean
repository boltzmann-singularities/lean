module

public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Conservation.Polar
public import BoltzmannBlowup.Data.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Maxwell molecules in the incompressible scaling

The equations `eq:BE` and `eq:NS` and the profile condition `eq:profile`
use the scaling of §1. The collision kernel is constant and the angular
measure is a probability measure. The time and space rescalings are explicit.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid

/-- A time-dependent spatial vector field. -/
abbrev Field := ℝ → Vel → Vel

/-- A position and a velocity. -/
abbrev Phase := Vel × Vel

/-- Integrand for the weighted phase norm. -/
def phaseWeight (j : ℝ) (f : Vel → Vel → ℝ) (p : Phase) : ℝ :=
  bracket p.2 ^ j * |f p.1 p.2|

/-- Integrand of the Maxwell molecule gain. -/
def QplusTerm (f g : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  f (postV v p.1 p.2.val) * g (postW v p.1 p.2.val)

/-- Gain averaged over the uniform outgoing direction. -/
def Qplus (f g : Vel → ℝ) (v : Vel) : ℝ := ∫ p, QplusTerm f g v p ∂collisionMeasure

/-- Velocity integral of a slice. -/
def mass (f : Vel → ℝ) : ℝ := ∫ v, f v

/-- Symmetric polarisation of the collision operator. -/
def Q (f g : Vel → ℝ) (v : Vel) : ℝ := Qplus f g v - (f v * mass g + g v * mass f) / 2

/-- Unit centred Maxwellian. -/
def M (v : Vel) : ℝ := ((2 * Real.pi) ^ (-(3:ℝ)/2)) * Real.exp (-(‖v‖^2) / 2)

/-- Square root of the Maxwellian. -/
def sqrtM (v : Vel) := Real.sqrt (M v)

/-- Local particle density. -/
def rho (F : Gas) (t : ℝ) (x : Vel) : ℝ := mass (F t x)

/-- Full rescaled current, including its potential part. -/
def current (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) : Vel := ε⁻¹ • ∫ v, F t x v • v

/-- Position after free flight of duration t. -/
def freeX (ε t : ℝ) (x v : Vel) : Vel := x + (t / ε) • v

/-- Endpoint of the free flight at time T. -/
def Y (ε T t : ℝ) (x v : Vel) := freeX ε (T - t) x v

/-- Width exponent b. -/
def transportB : ℝ := 7/8

/-- Velocity exponent p. -/
def decayP : ℝ := 3 - 1/128

/-- Derivative exponent q. -/
def decayQ : ℝ := 2 + 1/128

/-- Time distance to T truncated at one. -/
def timeScale (T t : ℝ) := min (1:ℝ) |T-t|

/-- Time majorant k, used off T. -/
def timeWeight (T t : ℝ) := timeScale T t ^ (-transportB)

/-- Transported narrow weight Nⱼ. -/
def narrow (ε T j : ℝ) (t : ℝ) (x v : Vel) :=
  bracket v ^ (-j) * (bracket ((bracket v ^ transportB) • Y ε T t x v)) ^ (-8:ℝ)

/-- Broad spatial weight with indices h and μ. -/
def broad (h μ : ℝ) (x v : Vel) :=
  bracket v ^ (-h) * (bracket ((bracket v)⁻¹ • x)) ^ (-μ)

/-- Transported solution envelope W. -/
def envelope (ε T t : ℝ) (x v : Vel) := narrow ε T decayP t x v + bracket v ^ (-(9:ℝ)/2)

/-- Real weighted norm used with an integrability condition. -/
def phaseNorm (j : ℝ) (f : Vel → Vel → ℝ) :=
  ∫ p : Vel × Vel, bracket p.2 ^ j * |f p.1 p.2| ∂volume.prod volume

/-- Parabolic spatial scale ℓ. -/
def ell (T t : ℝ) := Real.sqrt (T-t)

/-- Coordinate unit vector. -/
def axis (i : Fin 3) : Vel := EuclideanSpace.single i 1

end BoltzmannBlowup.Fluid
