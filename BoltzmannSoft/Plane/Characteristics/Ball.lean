module

public import BoltzmannSoft.Characteristics.Uniform.Ball
public import BoltzmannSoft.Plane.Characteristics.Shift

/-!
# Ball averages of the planar profile

For the proof of `eq:shift` (2.3) in §2.1, `profile_ball_integral`
preserves the logarithmic factor of B(M). We use a power strictly
between p and two to bound the logarithmic ratio at every scale,
then integrate that power directly on the ball.
This is the two-dimensional case in Remark 4 (Dimension two).
The common proof is `Uniform.profile_ball_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Set

namespace BoltzmannSoft.Plane.LineEstimate

/-- B(R) from §1.2 at a scalar radius, so `profile k v` is its value at V. -/
def scalarProfile (k : Kernel) (R : ℝ) : ℝ :=
  1 / (R ^ degree k * Real.log (Real.exp 1 + R) ^ (9/10 : ℝ))

/-- B(R) is positive at every positive radius. -/
theorem scalarProfile_pos (k : Kernel) {R : ℝ} (hR : 0 < R) : 0 < scalarProfile k R :=
  Uniform.scalarProfile_pos (uniformParameters k) hR

/-- Monotonicity of both factors in the denominator. -/
theorem scalarProfile_antitone (k : Kernel) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    scalarProfile k y ≤ scalarProfile k x :=
  Uniform.scalarProfile_antitone (uniformParameters k) hx hxy

/-- Scaling B by a factor A ≥ 1 loses at most Aᵖ times a logarithm. -/
theorem scalarProfile_dilate (k : Kernel) {x M A : ℝ} (hx : 0 < x) (hM : 0 < M)
    (hA : 1 ≤ A) (h : M ≤ A * x) :
    scalarProfile k x ≤ A ^ degree k * (1 + Real.log A) * scalarProfile k M :=
  Uniform.scalarProfile_dilate (uniformParameters k) hx hM hA h

/-- Fixed dilation comparison used in the small-shift and fast-velocity cases. -/
theorem scalarProfile_four (k : Kernel) {y : Vel} {M : ℝ} (hM : 0 < M)
    (h : M ≤ 4 * bracket y) : profile k y ≤ 256 * scalarProfile k M :=
  Uniform.scalarProfile_four (uniformParameters k) hM h

/-- Constant in the ball estimate. Both small denominators are
strictly positive because the potential is soft. -/
def ballCost (p : ℝ) : ℝ :=
  (1 + 1 / ((2 - p) / 2)) * radialCost ((2 - p) / 2) 1

/-- The exponent left after absorbing the slowly varying logarithm. -/
theorem profile_slack (k : Kernel) : 0 < (2 - degree k) / 2 :=
  Uniform.profile_slack (uniformParameters k)

/-- Positivity of the ball constant. -/
theorem ballCost_pos (k : Kernel) : 0 < ballCost (degree k) :=
  by
    have h := Uniform.ballCost_pos (uniformParameters k)
    simp only [Uniform.ballCost, Uniform.radialCost, Uniform.area_two] at h
    exact h

/-- Integral of B(⟨y⟩) over the ball of radius M, with the exact
logarithmic factor from (2.3). -/
theorem profile_ball_integral (k : Kernel) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (profile k) (ball (0 : Vel) M) ∧
    (∫ y in ball (0 : Vel) M, profile k y) ≤ ballCost (degree k) * M ^ 2 * scalarProfile k M :=
  by
    have h := Uniform.profile_ball_integral (uniformParameters k) hM
    simp only [Uniform.ballCost, Uniform.radialCost, Uniform.area_two] at h
    exact h

end BoltzmannSoft.Plane.LineEstimate
