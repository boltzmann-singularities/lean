module

public import Boltzmann.Geometry.RadialTail

/-!
# Integrating radial and planar majorants

Section 3, `eq:large`. After the perpendicular exchange there are two
decaying radial tails and a translated planar integral. We estimate their sum
using only the indicated signs of the degrees and b > 2.

Equation (3.3) (`eq:large`). See `Geometry.planeEnvelope_eq` and
`Geometry.planeEnvelope_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Sum of the three terms after separating the radial integration. -/
def planeEnvelope (D B C d₁ d₂ b V τ : ℝ) (y : Vel) (r : ℝ) (e : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal D * radialTail d₁ V r +
    (ENNReal.ofReal B * radialTail d₂ V r +
      ENNReal.ofReal C * ENNReal.ofReal (r * (τ ^ 2 * bracket (y + τ • r • e) ^ (-b))))

/-- On the velocity-drop region there is no cutoff in the radial majorants. -/
theorem planeEnvelope_eq {D B C V r : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hv : 0 < V) (hr : V / 2 ≤ r) (d₁ d₂ b τ : ℝ) (y e : Vel) :
    planeEnvelope D B C d₁ d₂ b V τ y r e =
      ENNReal.ofReal (D * ((r / V) ^ d₁ / r) +
        (B * ((r / V) ^ d₂ / r) + C * (r * (τ ^ 2 * bracket (y + τ • r • e) ^ (-b))))) := by
  have hr' : 0 < r := by linarith
  have h : V / 4 < r := by linarith
  have hb := bracket_pos (y + τ • r • e)
  rw [planeEnvelope, radialTail, radialTail, ite_eq_left h, ite_eq_left h,
    ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem planeEnvelope_integral (D B C d₁ d₂ b V τ : ℝ) (y q : Vel) :
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ e, planeEnvelope D B C d₁ d₂ b V τ y r e ∂azimuth q) =
      ENNReal.ofReal D * (∫⁻ r in Ioi (0 : ℝ), radialTail d₁ V r) +
        (ENNReal.ofReal B * (∫⁻ r in Ioi (0 : ℝ), radialTail d₂ V r) +
          ENNReal.ofReal C * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ e,
            ENNReal.ofReal (r * (τ ^ 2 * bracket (y + τ • r • e) ^ (-b))) ∂azimuth q) := by
  have hm₁ : Measurable (fun r => ENNReal.ofReal D * radialTail d₁ V r) :=
    measurable_const.mul (measurable_radialTail _ _)
  have hm₂ : Measurable (fun r => ENNReal.ofReal B * radialTail d₂ V r) :=
    measurable_const.mul (measurable_radialTail _ _)

  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hm₂, ← lintegral_add_left hm₁]
  refine lintegral_congr fun r => ?_
  unfold planeEnvelope
  rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
    lintegral_const, lintegral_const,
    measure_univ, mul_one, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Uniform bound in the translation and dilation parameters. -/
theorem planeEnvelope_bound {D B C d₁ d₂ b V : ℝ} {q : Vel}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd₁ : d₁ < 0) (hd₂ : d₂ < 0) (hb : 2 < b) (hv : 0 < V) (hq : q ≠ 0)
    (τ : ℝ) (y : Vel) :
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ e, planeEnvelope D B C d₁ d₂ b V τ y r e ∂azimuth q) ≤
      ENNReal.ofReal (D * radialMass d₁ + (B * radialMass d₂ + C * planeMass b)) := by
  have hd₁' := radialMass_pos hd₁
  have hd₂' := radialMass_pos hd₂
  have hb' := planeMass_nonneg b
  rw [planeEnvelope_integral, radialTail_integral hd₁ hv, radialTail_integral hd₂ hv,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hC]
  exact add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_right (lintegral_plane_tail hb hq τ y) _))

end Boltzmann.Geometry
