module

public import Boltzmann.Collision.Operator
public import Boltzmann.Construction.Coefficients

/-!
# The regularised operators

The family `Q_{n,j}` for Proposition 3 (`prop:uniform`) uses the same angular
measure for every radial order. The index j counts differentiations of the radial
multiplier, including the volume correction for dilations.

Main declarations
* `regularQ`
* `regularQ_zero`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory

/-- Carleman operator on phase profiles using the j-th regularised coefficient. -/
def regularQ (γ : ℝ) (μ : Measure ℝ) (n : ℝ) (j : ℕ) (f g : Gas) : Gas := fun t x v =>
  carleman (radialWord γ n j) μ (f t x) (g t x) v

/-- The order-zero operator is exactly the regularised equation. -/
theorem regularQ_zero (γ : ℝ) (μ : Measure ℝ) (n : ℝ) (f g : Gas) (t : ℝ) (x v : Vel) :
    regularQ γ μ n 0 f g t x v = carleman (radialApprox γ n) μ (f t x) (g t x) v := rfl

/-- Equality on a single slice suffices. -/
theorem regularQ_congr (γ : ℝ) (μ : Measure ℝ) (n : ℝ) (j : ℕ)
    {f g f' g' : Gas} {t : ℝ} (hf : f t = f' t) (hg : g t = g' t) :
    regularQ γ μ n j f g t = regularQ γ μ n j f' g' t := by
  funext x v
  rw [regularQ, regularQ, hf, hg]

end Boltzmann
