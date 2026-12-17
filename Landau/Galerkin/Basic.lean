module

public import Landau.Bernstein.Energy
public import Landau.Data.Coordinates
public import Landau.Linear.Definitions
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Fourier–Galerkin problem in §3.1

The linear increment in the delayed problem is constructed on a cube
using Fourier projection. Spatial differentiations are ordered words
with scale one, so all six coordinate directions carry equal weight.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Bernstein

/-- Frozen second-order operator with three columns. -/
def op (V : Fin 3 → Phase → Phase) (u : Phase → ℝ) (x : Phase) : ℝ :=
  Linear.diffusion (fun l => V l x) u x

/-- Matrix entry of the product of the column matrix and its transpose. -/
def coeff (V : Fin 3 → Phase → Phase) (i j : Direction) (x : Phase) : ℝ :=
  ∑ l, phaseCoord (V l x) i * phaseCoord (V l x) j

/-- Sum of squares of the coordinate derivatives of order at most m. -/
def energy (m : ℕ) (u : Phase → ℝ) (x : Phase) : ℝ :=
  ∑ i : Index m, mixed i.2 1 u x ^ 2

/-- Sum of the good squares at all orders through m. -/
def dissipation (m : ℕ) (V : Fin 3 → Phase → Phase) (u : Phase → ℝ) (x : Phase) : ℝ :=
  ∑ i : Index m, ∑ l, (fderiv ℝ (mixed i.2 1 u) x (V l x)) ^ 2

/-- Integrated square Sobolev norm on the box. -/
def energySq (Q : Set Phase) (m : ℕ) (u : Phase → ℝ) : ℝ := ∫ x in Q, energy m u x

/-- A finite expansion with real-valued smooth modes and continuous test functions. -/
structure Projector (Q : Set Phase) where
  /-- Finite index set of the expansion. -/
  ι : Type
  /-- Enumeration of the real modes. -/
  [finite : Fintype ι]
  /-- Synthesis functions. -/
  mode : ι → Phase → ℝ
  /-- Analysis functions, including the volume normalisation. -/
  test : ι → Phase → ℝ
  /-- All modes are smooth on the ambient vector space. -/
  smooth : ∀ i, ContDiff ℝ ∞ (mode i)
  /-- Continuous tests suffice for the coefficient ODE. -/
  continuous : ∀ i, Continuous (test i)

attribute [instance] Projector.finite

namespace Projector
variable {Q : Set Phase} (P : Projector Q)

/-- Synthesis from a finite coefficient vector. -/
def synth (c : P.ι → ℝ) (x : Phase) : ℝ := ∑ i, c i * P.mode i x

/-- Coefficients obtained by testing the field. -/
def analyse (u : Phase → ℝ) (i : P.ι) : ℝ := ∫ x in Q, P.test i x * u x

/-- The projected function. -/
def apply (u : Phase → ℝ) : Phase → ℝ := P.synth (P.analyse u)

/-- Membership in the finite-dimensional space of modes. -/
def InRange (u : Phase → ℝ) : Prop := ∃ c, u = P.synth c

/-- Properties of the real Fourier projection used by the energy argument. -/
structure Spectral : Prop where
  /-- Orthogonality of the residual to each mode. -/
  orthogonal : ∀ i u, Continuous u →
    (∫ x in Q, P.mode i x * P.apply u x) = ∫ x in Q, P.mode i x * u x
  /-- Every spatial derivative of a synthesis function stays in the space. -/
  stable : ∀ {n : ℕ} (I : Word n) (i : P.ι), P.InRange (mixed I 1 (P.mode i))
  /-- For interior data all derivatives commute with projection. -/
  commute : ∀ {n : ℕ} (I : Word n) (u : Phase → ℝ), ContDiff ℝ ∞ u →
    tsupport u ⊆ interior Q → mixed I 1 (P.apply u) = P.apply (mixed I 1 u)

end Projector

/-- A smooth spatial linear problem, with all coefficient supports in K. -/
structure Slab (a b : ℝ) (K : Set Phase) (V : Fin 3 → ℝ → Phase → Phase)
    (F : ℝ → Phase → ℝ) : Prop where
  /-- Time orientation. -/
  time : a ≤ b
  /-- Common compact support. -/
  compact : IsCompact K
  /-- Regularity of the columns. -/
  columns : ∀ l, Linear.SpatiallySmooth a b (V l)
  /-- Regularity of the forcing. -/
  forcing : Linear.SpatiallySmooth a b F
  /-- Spatial support of the coefficients. -/
  outside : ∀ t ∈ Icc a b, ∀ x ∉ K, F t x = 0 ∧ ∀ l, V l t x = 0

/-- Unprojected right hand side at time t. -/
def rhs (V : Fin 3 → ℝ → Phase → Phase) (F U : ℝ → Phase → ℝ) (t : ℝ) (x : Phase) :=
  op (fun l => V l t) (U t) x + F t x

/-- Galerkin solution with zero initial increment. -/
structure GalerkinSolution {Q : Set Phase} (P : Projector Q) (a b : ℝ)
    (V : Fin 3 → ℝ → Phase → Phase) (F U : ℝ → Phase → ℝ) : Prop where
  /-- Joint continuity through all spatial orders. -/
  regular : Linear.SpatiallySmooth a b U
  /-- U has the prescribed zero initial value. -/
  initial : U a = 0
  /-- All slices live in the finite-dimensional space. -/
  modes : ∀ t ∈ Icc a b, P.InRange (U t)
  /-- The projected equation in the ambient space. -/
  equation : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x)
    (P.apply (rhs V F U t) x) (Icc a b) t

end Landau.Galerkin
