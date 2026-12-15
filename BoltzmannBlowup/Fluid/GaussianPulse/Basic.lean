module

public import BoltzmannBlowup.Fluid.Pulse.Net
public import BoltzmannBlowup.Fluid.Pulse.Cell
public import BoltzmannBlowup.Fluid.Pulse.Time

/-!
# The Gaussian pulse in the original dyadic variables

Section 3, (3.4) (`eq:pulse`) and (3.6) (`eq:data`). The positive
correction has algebraic tails in both directions. In particular the
velocity at a fixed position need not belong to a finite union of shells.
The common variables are `shape`, `shell` and the full tail `series`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

/-- Velocity exponent of the Gaussian construction. -/
def speedPower : ℝ := 1/64

/-- Density exponent of the two alternatives in (3.4). -/
def exponent (b : Bool) : ℝ := if b then 1/128 else -1/256

/-- Spatial length of the $n$th shell. -/
def radius (n : ℕ) : ℝ := sc n (-1)

/-- Speed in the packet coordinates, $K_n$. -/
def speed (n : ℕ) : ℝ := sc n speedPower

/-- Axial scale $B_n$. -/
def axialScale (n : ℕ) : ℝ := sc n β

/-- Spatial speed scale in the physical variables. -/
def velocity (ε : ℝ) (n : ℕ) : ℝ := ε * sc n (1+speedPower)

/-- A smooth radial cutoff equal to one on $[1,3]$ with support in $(1/2,4)$
on the nonnegative half-line. -/
def ζ (s : ℝ) : ℝ := Real.smoothTransition (2*s^2-1) * Real.smoothTransition (10-s^2)

/-- The signed axial coordinate along $z$. -/
def axial (z y : Vel) : ℝ := ⟪y,z⟫ / ‖z‖

/-- The two inverse bracket weights at exponent $-24$. -/
def shape (n : ℕ) (y z : Vel) : ℝ :=
  ((1 + ‖transverse z y‖^2)^12)⁻¹ * ((1 + (axial z y / axialScale n)^2)^12)⁻¹

/-- The positive correction $P_n$ before multiplication by the Gaussian. -/
def correction (d : ℝ) (n : ℕ) (p : Phase) : ℝ :=
  sc n (-d) * (speed n ^ 3)⁻¹ * ζ (‖p.2‖ / speed n) * shape n p.1 p.2

/-- The Gaussian written in packet coordinates. -/
def gaussian (n : ℕ) (y : Vel) : ℝ := Real.exp (-‖radius n • y‖^2)

/-- The positive population after multiplication by the Gaussian. -/
def positivePart (d : ℝ) (n : ℕ) (p : Phase) : ℝ :=
  gaussian n p.1 * correction d n p

/-- Signed population after multiplication by the Gaussian. -/
def signedPart (S : Packets) (n : ℕ) (p : Phase) : ℝ :=
  gaussian n p.1 * (S.P n).A (speed n) p

/-- The full summand in packet coordinates. -/
def profile (S : Packets) (d : ℝ) (n : ℕ) (p : Phase) : ℝ :=
  signedPart S n p + positivePart d n p

/-- Packet current at scaled time $s$. -/
def flux (f : Phase → ℝ) (s : ℝ) (y : Vel) : Vel :=
  ∫ z : Vel, f (y + s • z, z) • z

/-- Packet density at scaled time $s$. -/
def massAt (f : Phase → ℝ) (s : ℝ) (y : Vel) : ℝ :=
  ∫ z : Vel, f (y + s • z, z)

/-- A single term of (3.4) in physical coordinates. -/
def shell (ε T : ℝ) (S : Packets) (d : ℝ) (n : ℕ) : Gas :=
  fun t x v => (radius n / ε)^3 * profile S d n (chart ε T n t x v)

/-- A finite sum starting at shell $N$ and comprising $J$ successive terms. -/
def segment (ε T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) : Gas :=
  ∑ j ∈ Finset.range J, shell ε T S d (N+j)

/-- The Gaussian sum starting at shell $N$. -/
def series (ε T : ℝ) (S : Packets) (d : ℝ) (N : ℕ) : Gas :=
  fun t x v => ∑' j, shell ε T S d (N+j) t x v

end BoltzmannBlowup.Fluid.GaussianPulse
