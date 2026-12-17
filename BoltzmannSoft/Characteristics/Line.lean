module

public import BoltzmannSoft.Conventions
public import BoltzmannSoft.Characteristics.Uniform.Time

/-!
# Integration along a line

Section 2.1, `eq:line` (2.1). With the nonzero relative velocity
`u = w - v`, `line_projection` projects the partner Gaussian onto
the direction of u. The bound `gaussian_line_bound_on` is uniform
in Y and T because the common proof in `Uniform.Time` integrates
the majorant over the entire real line.
-/

@[expose] public section

open MeasureTheory

namespace BoltzmannSoft

/-- Projecting onto the line gives a scalar Gaussian centred at the
time of closest approach to the origin. -/
theorem line_projection (Y u : Vel) (hu : u ≠ 0) (s : ℝ) :
    ‖u‖ ^ 2 * (s - (1 + inner ℝ Y u / ‖u‖ ^ 2)) ^ 2 ≤ ‖Y + (1 - s) • u‖ ^ 2 :=
  Uniform.line_projection Y u hu s

/-- The time integral of the partner Gaussian on `[0,T]` in `eq:line`.
Only nonzero relative velocity is required. -/
theorem gaussian_line_bound_on (T : ℝ) (Y u : Vel) (hu : u ≠ 0) :
    (∫ s : ℝ in Set.Icc 0 T, Real.exp (-(‖Y + (1 - s) • u‖ ^ 2))) ≤
      Real.sqrt Real.pi / ‖u‖ :=
  Uniform.gaussian_line_bound_on T Y u hu

/-- The estimate in `eq:line` on the interval `[0,2]`. -/
theorem gaussian_line_bound (Y u : Vel) (hu : u ≠ 0) :
    (∫ s : ℝ in Set.Icc 0 2, Real.exp (-(‖Y + (1 - s) • u‖ ^ 2))) ≤
      Real.sqrt Real.pi / ‖u‖ :=
  gaussian_line_bound_on 2 Y u hu

end BoltzmannSoft
