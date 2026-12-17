module

public import Landau.Conventions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coulomb diffusion and derivatives in moving coordinates

The operators in (1.1) (`eq:Landau`) and (2.1) (`eq:g`) are defined
entrywise. The Hessians are genuine second Fréchet derivatives, evaluated
on the indicated pairs of vectors. We specify absolute integrability
separately, since the Bochner integral has a default value on a
nonintegrable function.

For (2.2) (`eq:weight`) and the differentiation of (3.3) (`eq:delay`),
a word records the direction of each derivative. Its positions are
distinguishable, also when the directions repeat. The two directions are
Z for `false` and W for `true`.
-/

@[expose] public section
noncomputable section

namespace Landau

open MeasureTheory Set

/-- A real three-by-three matrix. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Unit coordinate vectors in three-space. -/
def basisVec (i : Fin 3) : Vel := EuclideanSpace.single i 1

/-- Pairing of the matrix with two vectors, with the first vector on the left. -/
def form (A : Mat) (c d : Vel) : ℝ := ∑ i, ∑ j, A i j * c i * d j

/-- Coulomb diffusion kernel. At the singular point u = 0
the formula is interpreted as zero. -/
def K (u : Vel) : Mat := Matrix.of fun i j =>
  ‖u‖⁻¹ * ((if i = j then 1 else 0) - u i * u j / ‖u‖ ^ 2)

/-- The matrix A in (1.1) for a single velocity slice. -/
def collisionMatrix (h : Vel → ℝ) (v : Vel) : Mat := Matrix.of fun i j =>
  ∫ w, K (v - w) i j * h w

/-- Absolute integrability of all entries defining A at v. -/
def FiniteCollision (h : Vel → ℝ) (v : Vel) : Prop :=
  ∀ i j, Integrable (fun w => K (v - w) i j * h w)

/-- Nondivergence form of the Landau–Coulomb collision term in (1.1). -/
def collision (h : Vel → ℝ) (v : Vel) : ℝ :=
  (∑ i, ∑ j, collisionMatrix h v i j *
    fderiv ℝ (fderiv ℝ h) v (basisVec i) (basisVec j)) + 8 * Real.pi * h v ^ 2

/-- The velocity derivative at fixed position, in the moving coordinates. -/
def yDir (s : ℝ) (i : Fin 3) : Phase := (s • basisVec i, basisVec i)

/-- Matrix in (2.1), before applying the optional cut-off. -/
def diffusion (s : ℝ) (g : Phase → ℝ) (q : Phase) : Mat := Matrix.of fun i j =>
  ∫ u, K u i j * g (q.1 - s • u, q.2 - u)

/-- The operator A : Y² at a point, with A held fixed. -/
def diffuse (s : ℝ) (A : Mat) (g : Phase → ℝ) (q : Phase) : ℝ :=
  ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) q (yDir s i) (yDir s j)

/-- A component of either Z or W, as specified by the first entry. -/
abbrev Direction := Bool × Fin 3

/-- An ordered list of n directions, indexed by their derivative positions. -/
abbrev Word (n : ℕ) := Fin n → Direction

/-- Number of W factors, called j(I) in §2. -/
def wCount {n : ℕ} (I : Word n) : ℕ :=
  (Finset.univ.filter fun i => (I i).1 = true).card

/-- Vector at which to evaluate a differential in the specified direction. -/
def dir (s : ℝ) (d : Direction) : Phase :=
  if d.1 then (s • basisVec d.2, 0) else (0, basisVec d.2)

/-- A mixed derivative in the commuting directions of §2. -/
def mixed {n : ℕ} (I : Word n) (s : ℝ) (g : Phase → ℝ) (q : Phase) : ℝ :=
  iteratedFDeriv ℝ n g q (dir s ∘ I)

/-- The bound Nₖ(g) ≤ N in §2, expressed without a totalised supremum. -/
def NormBound (k : ℕ) (s N : ℝ) (g : Phase → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄, n ≤ k → ∀ (I : Word n) (q : Phase),
    |mixed I s g q| ≤ N * weight (wCount I) s q.1 q.2

/-- The right hand side of the transformed equation (2.1). -/
def movingRhs (ε s : ℝ) (g : Phase → ℝ) (q : Phase) : ℝ :=
  ε * (diffuse s (diffusion s g q) g q + 8 * Real.pi * g q ^ 2)

/-- Physical density corresponding to g in §2. -/
def physical (ε : ℝ) (g : ℝ → Phase → ℝ) : Gas :=
  fun t x v => ε * g t (x + (1 - t) • v, v)

end Landau
