module

public import BoltzmannSoft.Plane.Conventions
public import BoltzmannSoft.Characteristics.Uniform.Time

/-!
# The planar Gaussian along a line

Section 2.1, `eq:line` (2.1). For `u = w - v ≠ 0`, `line_projection`
projects the partner Gaussian onto the direction of u. Integrating
this majorant over the whole real line makes `gaussian_line_bound_on`
uniform in Y and the finite upper endpoint.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section

open MeasureTheory

namespace BoltzmannSoft.Plane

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

end BoltzmannSoft.Plane
