module

public import BoltzmannBlowup.Regularity.Mixed
public import BoltzmannBlowup.Signed.Uniform
public import BoltzmannBlowup.Mild.Continuity

/-!
# Pre-focus mixed derivatives with common constants

For §2.5 after `eq:product` (2.7), keep the space of admissible
kernels and solutions as a parameter throughout the differentiation.
`Family` records one expression for all parameters. This retains
the polynomial degree and multiplicative constant when differentiating
in time. `Family.single` recovers the ordinary collision family at
each parameter.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular.Uniform

/-- A kernel, an admissible amplitude and a solution of the damped integral equation. -/
structure Sample where
  /-- Hard potential including both endpoints. -/
  k : Kernel
  /-- Amplitude in (1.2). -/
  d : ℝ
  /-- Solution in physical coordinates. -/
  f : Gas
  /-- Strictly positive amplitude. -/
  hd : 0 < d
  /-- Numerical upper bound. -/
  hs : d ≤ SmallData.threshold
  /-- The weighted fixed point property. -/
  hf : IsMildFixedPoint k d f

/-- Pull a solution back along its free lines. -/
def Sample.F (b : Sample) : Field := moving b.f

/-- Phase derivatives of a member of the solution family. -/
theorem Sample.jets (b : Sample) {T : ℝ} (hT : T < 1) : PhaseJets T b.F :=
  moving_jets b.hf ((b.hf.continuousOn b.hd b.hs).mono fun _ hp => hp.1) hT

/-- Collision multipliers with a shared polynomial bound on relative speed. -/
structure CommonPoly (a : Sample → CollisionSpace → ℝ) : Prop where
  /-- Continuity at each parameter. -/
  cont : ∀ b, Continuous (a b)
  /-- The same polynomial for all parameters. -/
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∃ n : ℕ, ∀ b, ∀ p : CollisionSpace,
    |a b p| ≤ A * (1 + ‖p.1‖) ^ n

/-- A uniformly bounded multiplier has polynomial growth at each parameter. -/
theorem CommonPoly.single {a : Sample → CollisionSpace → ℝ} (ha : CommonPoly a) (b : Sample) :
    Poly (a b) := by
  obtain ⟨A,hA,n,h⟩ := ha.bound
  exact ⟨ha.cont b,A,hA,n,h b⟩

/-- A polynomial times the output Gaussian, with one bound for every solution. -/
def Growth (T : ℝ) (U : Sample → Field) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ b, ∀ t ∈ Icc 0 T, ∀ z : Phase,
    |U b t z| ≤ C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4)

/-- A common expression formed from phase derivatives, sums and collisions. -/
inductive Family (T : ℝ) : (Sample → Field) → Prop
  /-- Phase jet in a fixed list of directions. -/
  | base (l : List Phase) : Family T (fun b => jet b.F l)
  /-- The zero field. -/
  | zero : Family T (fun _ _ _ => 0)
  /-- Addition. -/
  | add {U V : Sample → Field} (hu : Family T U) (hv : Family T V) :
      Family T (fun b t z => U b t z + V b t z)
  /-- Multiplication by a scalar independent of the parameters. -/
  | scale (r : ℝ) {U : Sample → Field} (hu : Family T U) :
      Family T (fun b t z => r * U b t z)
  /-- Collision of two fields. -/
  | collide (S : Split) {a : Sample → CollisionSpace → ℝ} (ha : CommonPoly a)
      {U V : Sample → Field} (hu : Family T U) (hv : Family T V) :
      Family T (fun b => bilinear S (a b) (U b) (V b))
  /-- Replace representatives in the ordinary collision family outside the slab. -/
  | agree {U V : Sample → Field} (hu : Family T U)
      (hv : ∀ b : Sample, Cascade b.F (V b))
      (he : ∀ b, ∀ t ∈ Icc 0 T, ∀ z, V b t z = U b t z) : Family T V

variable {T : ℝ} {U : Sample → Field}

/-- Specialisation to any one fixed solution preserves the collision family. -/
theorem Family.single (hu : Family T U) (b : Sample) : Cascade b.F (U b) := by
  induction hu with
  | base l => exact .base l
  | zero => exact .zero
  | add _ _ h g => exact .add h g
  | scale r _ h => exact .scale r h
  | collide S ha _ _ h g => exact .collide S (ha.single b) h g
  | agree _ hv _ _ => exact hv b

/-- Joint continuity on every pre-focus slab, parameter by parameter. -/
theorem Family.tame (hu : Family T U) (hT : T < 1) (b : Sample) : Tame T (U b) :=
  (hu.single b).tame (b.jets hT) hT

/-- A common expression for the phase derivative in any prescribed direction. -/
def PhaseMember (T : ℝ) (U : Sample → Field) : Prop :=
  ∀ v : Phase, ∃ V, Family T V ∧ ∀ b, ∀ t ∈ Icc 0 T, ∀ z,
    HasLineDerivAt ℝ (U b t) (V b t z) z v

/-- A common expression for the time derivative on the open interval. -/
def TimeField (T : ℝ) (U : Sample → Field) : Prop :=
  ∃ V, Family T V ∧ ∀ b, ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun u => U b u z) (V b t z) t

end BoltzmannBlowup.Regular.Uniform
