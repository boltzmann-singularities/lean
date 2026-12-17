module

public import Boltzmann.Fast.Flow

/-!
# Fixed-kernel estimates used to propagate smoothness in §4

The finite angular measure and the regularised radial density give
a bounded bilinear operator on continuous weighted slices. The higher
kernels are the radial derivatives appearing in `eq:commute`. Bounds in
this file may depend on the regularisation. We separate the fixed-kernel
estimates from the evolution argument so that the time of propagation
will depend only on the undifferentiated solution bound.

Equation (4.3) (`eq:commute`). See `WeightedSlab` and `SmoothKernel`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set
open scoped ContDiff

/-- Weighted control on a time slice. -/
def SliceBound (p t B : ℝ) (f : Gas) : Prop :=
  ∀ x v, |f t x v| ≤ B * W p t x v

/-- Continuous slice in the space with norm `sup |f|/W`. -/
structure KernelSlice (p t : ℝ) (f : Gas) : Prop where
  continuous : Continuous (fun z : Vel × Vel => f t z.1 z.2)
  bound : ∃ B : ℝ, 0 ≤ B ∧ SliceBound p t B f

/-- A phase-smooth slice satisfying the fixed-kernel bounds at all word orders. -/
structure KernelSmooth (p t : ℝ) (f : Gas) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)
  bound : ∀ I, ∃ B : ℝ, 0 ≤ B ∧ SliceBound p t B (word I f)

/-- Uniform weighted control and joint continuity on a closed subinterval. -/
structure WeightedSlab (p s T : ℝ) (f : Gas) : Prop where
  continuous : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
    (Icc s T ×ˢ univ)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s T, SliceBound p t B f

/-- Fixed-kernel bilinear estimates and the one-field commutator `eq:commute`. -/
structure SmoothKernel (p : ℝ) (Q : ℕ → Gas → Gas → Gas) : Prop where
  /-- Only the slices at the given time enter the collision operator. -/
  congr : ∀ j {f f' g g' : Gas} {t : ℝ}, f t = f' t → g t = g' t →
    Q j f g t = Q j f' g' t
  /-- Additivity on the first factor. -/
  sub_left : ∀ j, ∀ t ∈ Icc (0 : ℝ) 2, ∀ f g h, KernelSlice p t f →
    KernelSlice p t g → KernelSlice p t h → Q j (f - g) h t = Q j f h t - Q j g h t
  /-- Additivity on the second factor. -/
  sub_right : ∀ j, ∀ t ∈ Icc (0 : ℝ) 2, ∀ f g h, KernelSlice p t f →
    KernelSlice p t g → KernelSlice p t h → Q j f (g - h) t = Q j f g t - Q j f h t
  /-- Bilinear bound at every radial order. -/
  bound : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ (f g : Gas) (B D : ℝ),
    0 ≤ B → 0 ≤ D →
    Continuous (fun z : Vel × Vel => f t z.1 z.2) →
    Continuous (fun z : Vel × Vel => g t z.1 z.2) →
    SliceBound p t B f → SliceBound p t D g → SliceBound p t (C * B * D) (Q j f g)
  /-- Continuity up to either boundary. -/
  continuous : ∀ j s T, 0 ≤ s → s ≤ T → T ≤ 2 → ∀ f g,
    WeightedSlab p s T f → WeightedSlab p s T g → ContinuousOn
      (fun z : ℝ × Vel × Vel => Q j f g z.1 z.2.1 z.2.2) (Icc s T ×ˢ univ)
  /-- Phase differentiability at each time. -/
  differentiable : ∀ j, ∀ t ∈ Icc (0 : ℝ) 2, ∀ f g,
    KernelSmooth p t f → KernelSmooth p t g →
    Differentiable ℝ (fun z : Vel × Vel => Q j f g t z.1 z.2)
  /-- The commutation identity at one field, including the radial term. -/
  derivative : ∀ j, ∀ t ∈ Icc (0 : ℝ) 2, ∀ f g,
    KernelSmooth p t f → KernelSmooth p t g → ∀ Z : TransportField,
    Z.act (Q j f g) t = Q j (Z.act f) g t + Q j f (Z.act g) t +
      Fast.degree Z • Q (j + 1) f g t

end Boltzmann
