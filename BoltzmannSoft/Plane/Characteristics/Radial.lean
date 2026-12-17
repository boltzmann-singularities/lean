module

public import BoltzmannSoft.Plane.Characteristics.Constants
public import BoltzmannSoft.Characteristics.Uniform.Radial

/-!
# The planar radial integral

For §2.1, `eq:line` (2.1), `LineEstimate.radial_integral` combines the
radial integrations below and above V. The power a controls convergence
at the origin, while b controls the tail. With a = p − δ and b = δ this
replaces the final dyadic summation. A second application with a = 2 − p
will control the singularity of the translated profile in `eq:shift` (2.3).
This is the two-dimensional case in Remark 4 (Dimension two).
The common proof is `Uniform.radial_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Plane.LineEstimate

/-- A radial majorant, with transition at M and exponents a−2 and −b−2. -/
def radial (a b M r : ℝ) : ℝ := r ^ (a - 2) * (M / max M r) ^ (a + b)

/-- The radial majorant is nonnegative. -/
theorem radial_nonneg (a b : ℝ) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) :
    0 ≤ radial a b M r :=
  Uniform.radial_nonneg 2 a b hM hr

/-- Inside the transition radius only the inner power remains. -/
theorem radial_inner (a b : ℝ) {M r : ℝ} (hM : 0 < M) (hr : r ≤ M) :
    radial a b M r = r ^ (a - 2) :=
  Uniform.radial_inner 2 a b hM hr

/-- Bound the entire radial weight by its outer power. -/
theorem radial_le_outer {a b M r : ℝ} (hab : 0 ≤ a + b) (hM : 0 < M) (hr : 0 < r) :
    radial a b M r ≤ M ^ (a + b) * r ^ (-b - 2) :=
  Uniform.radial_le_outer (n := 2) hab hM hr

/-- The radial integral at scale M, including the two-dimensional
surface area factor. Both powers are strictly away from the endpoints. -/
theorem radial_integral {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    Integrable (fun u : Vel => radial a b M ‖u‖) ∧
    (∫ u : Vel, radial a b M ‖u‖) = radialCost a b * M ^ a :=
  by
    have h := Uniform.radial_integral 2 ha hb hM
    rw [Uniform.radialCost, Uniform.area_two] at h
    exact h

end BoltzmannSoft.Plane.LineEstimate
