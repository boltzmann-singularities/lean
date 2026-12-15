module

public import BoltzmannBlowup.Fluid.Statement

/-!
# Prescribed fields with weak gradients

Remark 2 after `th:main` allows an independent solenoidal target in
the profile space of `eq:profile`. We give a version on representatives
in L⁶ with weak gradient columns in L². All distances use the same sum
norm as for smooth representatives. The weak differentiation identities
are tested against smooth compactly supported scalar functions.

Remark 2 after Theorem 1. Main declarations
`RoughProfile`, `RoughMatches`, `RoughBoundedDensity`, `RoughConclusion`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

/-- Coordinates in three spatial dimensions. -/
abbrev Idx := Fin 3

/-- The three columns of a gradient. -/
abbrev Columns := Idx → Vel → Vel

/-- The gradient of a time-dependent vector field. -/
abbrev Gradient := ℝ → Columns

/-- Representatives of a vector field and its three gradient columns. -/
abbrev Data := (Vel → Vel) × Columns

/-- Record a time slice with its prescribed weak gradient. -/
def atTime (w : Field) (dw : Gradient) (t : ℝ) : Data := (w t, dw t)

/-- Record a spatial field with its classical derivative. -/
def classical (v : Vel → Vel) : Data := (v, fun i => spatialDerivative i v)

/-- The formula for the action of spatial rescaling on values and gradients. -/
def scale (r : ℝ) (A : Data) : Data :=
  (rescale r A.1, fun i x => r^2 • A.2 i (r • x))

/-- The rescaled path of the value and weak gradient. -/
def path (T : ℝ) (w : Field) (dw : Gradient) (r s : ℝ) : Data :=
  scale r (atTime w dw (T - r^2*s))

/-- The sum norm on the gradient columns. -/
def grad (A : Data) : ℝ := ∑ i, (eLpNorm (A.2 i) 2 volume).toReal

/-- The sum norm in X, always used with separate finiteness conditions. -/
def size (A : Data) : ℝ := (eLpNorm A.1 6 volume).toReal + grad A

/-- Finiteness in the product of L⁶ and three copies of L². -/
structure FiniteX (A : Data) : Prop where
  /-- Integrability of the values. -/
  value : MemLp A.1 6 volume
  /-- Integrability of each column. -/
  column : ∀ i, MemLp (A.2 i) 2 volume

/-- The columns are weak derivatives of the value. No pointwise
differentiability is required. -/
def Weak (A : Data) : Prop :=
  ∀ i : Idx, ∀ φ : Vel → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => φ x • A.2 i x) ∧
    Integrable (fun x => fderiv ℝ φ x (axis i) • A.1 x) ∧
    (∫ x, φ x • A.2 i x) = -(∫ x, fderiv ℝ φ x (axis i) • A.1 x)

/-- Solenoidality of a weak gradient is its almost everywhere zero trace. -/
def DivFree (A : Data) : Prop :=
  ∀ᵐ x ∂volume, ∑ i : Idx, A.2 i x i = 0

/-- Comparing the classical gradient of a rescaled field with the
rescaled weak gradient of a prescribed target. -/
def error (T : ℝ) (v w : Field) (dw : Gradient) (t : ℝ) : Data :=
  classical (rescale (ell T t) (v t)) - scale (ell T t) (atTime w dw t)

/-- Convergence in H¹ on each ball using weak partial derivatives. -/
def Local (T : ℝ) (A : ℝ → Data) : Prop :=
  (∀ t ∈ Ico 0 T, Weak (A t)) ∧
  ∀ R > (0:ℝ), let μ := volume.restrict (Metric.ball (0:Vel) R)
    (∀ t ∈ Ico 0 T, MemLp (A t).1 2 μ ∧ ∀ i, MemLp ((A t).2 i) 2 μ) ∧
    Tendsto (fun t => (eLpNorm (A t).1 2 μ).toReal) (𝓝[<] T) (𝓝 0) ∧
    ∀ i, Tendsto (fun t => (eLpNorm ((A t).2 i) 2 μ).toReal) (𝓝[<] T) (𝓝 0)

end BoltzmannBlowup.Fluid.Rough

namespace BoltzmannBlowup.Fluid

open Rough

/-- Hypothesis (H) for a solenoidal field in X with weak derivatives. -/
structure RoughProfile (T : ℝ) (w : Field) (dw : Gradient) : Prop where
  /-- Membership of each slice in the normed space. -/
  mem : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t)
  /-- Spatial weak derivative identities at each time. -/
  weak : ∀ t ∈ Ico 0 T, Weak (atTime w dw t)
  /-- Vanishing distributional divergence. -/
  div : ∀ t ∈ Ico 0 T, DivFree (atTime w dw t)
  /-- Strong continuity of the paths on the similarity window. -/
  continuous : ∀ r ∈ scaleRange T, ∀ s ∈ profileWindow,
    Tendsto (fun t => size (path T w dw r t - path T w dw r s))
      (𝓝[profileWindow] s) (𝓝 0)
  /-- Total boundedness of the family of paths in the uniform X distance. -/
  net : ∀ δ > (0:ℝ), ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
    ∀ r ∈ scaleRange T, ∃ r' ∈ R, ∀ s ∈ profileWindow,
      size (path T w dw r s - path T w dw r' s) ≤ δ
  /-- Positive lower limit of the rescaled homogeneous norm. -/
  lower : ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * grad (atTime w dw t)

/-- Part (iii) with a weakly differentiable target. -/
structure RoughMatches (ε T : ℝ) (w : Field) (dw : Gradient) (F : Gas) : Prop where
  /-- The unprojected current remains a smooth representative in X. -/
  mem : ∀ t ∈ Ico 0 T, MemX (current ε F t)
  /-- Membership of the rescaled error in X, including weak differentiation. -/
  regular : ∀ t ∈ Ico 0 T, FiniteX (error T (current ε F) w dw t) ∧
    Weak (error T (current ε F) w dw t)
  /-- The rescaled error tends to zero in X. -/
  limit : Tendsto (fun t => size (error T (current ε F) w dw t)) (𝓝[<] T) (𝓝 0)
  /-- Two-sided power law for the velocity gradient of the current. -/
  rate : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t) ^ (-(1:ℝ)/4) ≤ gradNorm (current ε F t) ∧
      gradNorm (current ε F t) ≤ C * (T-t) ^ (-(1:ℝ)/4)

/-- Bounded-density alternative with a weakly differentiable target. -/
structure RoughBoundedDensity (ε T : ℝ) (w : Field) (dw : Gradient) (F : Gas) : Prop where
  /-- Uniform density bound. -/
  bound : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ C
  /-- Local uniform convergence of the density. -/
  limit : ∀ R > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x : Vel, ‖x‖ ≤ R →
    |rho F t (ell T t • x) - 1| ≤ η
  /-- Intrinsic velocity convergence in local H¹. -/
  quotient : Local T (error T (bulk ε F) w dw)
  /-- Third derivative singularity. -/
  third : AxisUnbounded 3 T F
  /-- Quantitative second derivative singularity. -/
  second : SecondDerivativeRate T F
  /-- The density at the focus is finite and has been normalised to one. -/
  focus : (∀ t ∈ Icc 0 T, ∀ x, Integrable (F t x)) ∧
    ContinuousOn (Function.uncurry (rho F)) (Icc 0 T ×ˢ univ) ∧ rho F T 0 = 1

/-- All three families of Remark 2 for the same weak target profile. -/
def RoughConclusion (T : ℝ) (u w : Field) (dw : Gradient) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ bounded : Bool, ∃ F : ℕ → Gas, PreparedFamily ε T u F ∧
      ∀ n, RoughMatches (ε n) T w dw (F n) ∧ Continued (ε n) T (F n) ∧
        if bounded then RoughBoundedDensity (ε n) T w dw (F n) else Concentrates T (F n)) ∧
    ∃ G : ℕ → Gas, PreparedFamily ε T u G ∧ ∀ n, SmoothThrough (ε n) T (G n)

end BoltzmannBlowup.Fluid
