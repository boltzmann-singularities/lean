module

public import BoltzmannSoft.Plane.Characteristics.Radial
public import BoltzmannSoft.Plane.Collision.Geometry
public import BoltzmannSoft.Plane.Data.Analytic
public import BoltzmannSoft.Characteristics.Uniform.Shift

/-!
# Translated planar profiles in the characteristic integral

For §2.1, `eq:shift` (2.3), we average with the radial weight of
`eq:line` (2.1) in a single integral over all radii. In `shift_integral`
the translation parameter c can be arbitrarily small. Either the
translated bracket is comparable to V, or the relative radius is at
least V/(2c). In the latter case the tail supplies exactly the factor
c² needed for the change of variables. Local integrability in the
translated variable uses p < 2.
This is the two-dimensional case in Remark 4 (Dimension two).
The common proof is `Uniform.shift_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft.Plane.LineEstimate

/-- The dimension and decay hypotheses of the common characteristic estimates. -/
def uniformParameters (k : Kernel) : Uniform.Parameters 2 where
  degree := degree k
  degree_pos := degree_pos k
  degree_lt := by unfold degree; push_cast; linarith only [k.neg]
  dim_le := by norm_num

/-- Discard the logarithmic improvement when estimating the slow factor. -/
theorem profile_power (k : Kernel) (y : Vel) :
    profile k y ≤ bracket y ^ (-degree k) :=
  Uniform.profile_power (uniformParameters k) y

/-- Away from the translated origin the slow factor costs at most 8 V⁻ᵖ. -/
theorem profile_far (k : Kernel) {M : ℝ} (hM : 0 < M) {y : Vel}
    (hy : M ≤ 2 * bracket y) : profile k y ≤ 8 * M ^ (-degree k) :=
  Uniform.profile_far (uniformParameters k) hM hy

/-- Translation changes the bracket by at most the length of the translation. -/
theorem bracket_triangle (v z : Vel) :
    bracket v ≤ bracket (v - z) + ‖z‖ :=
  Uniform.bracket_triangle v z

/-- Uniform translation estimate used in place of summing the shell
averages of (2.3). The variable c is the fraction of the relative radius
of either outgoing velocity, or c = 1 for the partner velocity. -/
theorem shift_integral (k : Kernel) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    Integrable (fun u : Vel => radial (degree k - δ) δ (bracket v) ‖u‖ *
      profile k (v - c • u)) ∧
    (∫ u : Vel, radial (degree k - δ) δ (bracket v) ‖u‖ * profile k (v - c • u)) ≤
      shiftCost (degree k) δ * bracket v ^ (-δ) :=
  by
    have h := Uniform.shift_integral (uniformParameters k) hd hd₁ hpd v hc hc₁
    simp only [Uniform.shiftCost, Uniform.radialCost, Uniform.area_two] at h
    exact h

end BoltzmannSoft.Plane.LineEstimate
