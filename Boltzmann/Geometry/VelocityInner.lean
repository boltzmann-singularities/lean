module

public import Boltzmann.Geometry.PlaneEnvelope
public import Boltzmann.Geometry.VelocityInterpolation
public import Boltzmann.Geometry.VelocityWeight

/-!
# Velocity drop, the inner integral

Section 3, `eq:large`. At fixed q we integrate the velocity-drop term
using the polar coordinates in the plane perpendicular to q. The two
resulting terms are the spatial tail in v+q and the interpolated factor
`radialGain`.

Equation (3.3) (`eq:large`). See `Geometry.velocityPolar_le_envelope` and
`Geometry.velocity_inner`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- Bound for the spatial remainder, inside the velocity-drop region. -/
theorem velocityRemainder_envelope {b d η t : ℝ} (hb : 2 < b) (hd : d < η)
    (hη₀ : 0 ≤ η) (hη : η < 1) (ht : η = 0 ∨ t ≠ 1)
    (x v q e : Vel) {r : ℝ} (he : ‖e‖ = 1) (hv : bracket v / 2 ≤ r) :
    ENNReal.ofReal (velocityRemainder b d r t x v (v + r • e) q) ≤
      planeEnvelope
        ((12 : ℝ) ^ b * H t x (v + q) ^ (-b))
        ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * radialGain η (bracket x) |1 - t| (bracket v)))
        ((2 : ℝ) ^ b * (outerCoeff η d * radialGain η (bracket x) |1 - t| (bracket v)))
        (d - b) (d - η) b (bracket v) (1 - t) (Y t x v) r e := by
  have hv' := bracket_pos v
  have hx' := bracket_pos x
  have hh : 0 < H t x (v + q) := bracket_pos _
  have hr : 0 < r := by linarith
  have hg : 0 ≤ radialGain η (bracket x) |1 - t| (bracket v) := by
    unfold radialGain
    positivity
  have ho : 0 < outerCoeff η d := by unfold outerCoeff; positivity

  have he' : ‖v + r • e - v‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  have hi := radial_interpolation hb.le hd hη₀ hη ht he' hv x
  rw [planeEnvelope_eq (by positivity) (by positivity) (by positivity) hv' hv]
  apply ENNReal.ofReal_le_ofReal
  unfold velocityRemainder
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (2 : ℝ) ^ b by positivity)) _).trans
  rw [sq_abs, show H t x (v + r • e) = bracket (Y t x v + (1 - t) • r • e) by
    simp only [H, Y, smul_add, add_assoc]]
  exact le_of_eq (by ring)

/-- Integral coefficient of the spatial tail when both brackets decrease. -/
def doubleDropCoeff (b d : ℝ) : ℝ := (12 : ℝ) ^ b * radialMass (d - b)

/-- Integral coefficient for the terms obtained by radial interpolation. -/
def singleDropCoeff (b d η : ℝ) : ℝ := (2 : ℝ) ^ b *
  ((2 : ℝ) ^ b * radialMass (d - η) + outerCoeff η d * planeMass b)

/-- The coefficient of the spatial tail is nonnegative. -/
theorem doubleDropCoeff_nonneg {b d : ℝ} (h : d < b) : 0 ≤ doubleDropCoeff b d :=
  mul_nonneg (by positivity) (radialMass_pos (sub_neg.mpr h)).le

/-- The coefficient of the interpolated terms is nonnegative. -/
theorem singleDropCoeff_nonneg {d η : ℝ} (h : d < η) (b : ℝ) : 0 ≤ singleDropCoeff b d η := by
  have h₁ := radialMass_pos (sub_neg.mpr h)
  have h₂ := planeMass_nonneg b
  unfold singleDropCoeff outerCoeff
  positivity


/-- At fixed q the radial and planar envelope for the velocity part. -/
def velocityEnvelope (b d η t : ℝ) (x v q : Vel) : ℝ → Vel → ℝ≥0∞ :=
  planeEnvelope
    ((12 : ℝ) ^ b * H t x (v + q) ^ (-b))
    ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * radialGain η (bracket x) |1 - t| (bracket v)))
    ((2 : ℝ) ^ b * (outerCoeff η d * radialGain η (bracket x) |1 - t| (bracket v)))
    (d - b) (d - η) b (bracket v) (1 - t) (Y t x v)

/-- Uniform bound on the envelope for nonzero q. -/
theorem velocityEnvelope_bound {b d η : ℝ} (hb : 2 < b) (hd : d < η) (hη : η < 1)
    (t : ℝ) (x v : Vel) {q : Vel} (hq : q ≠ 0) :
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ e, velocityEnvelope b d η t x v q r e ∂azimuth q) ≤
      ENNReal.ofReal (doubleDropCoeff b d * H t x (v + q) ^ (-b) +
        singleDropCoeff b d η * radialGain η (bracket x) |1 - t| (bracket v)) := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  have hh : 0 < H t x (v + q) := bracket_pos _
  have hg : 0 ≤ radialGain η (bracket x) |1 - t| (bracket v) := by
    unfold radialGain
    positivity
  have ho : 0 < outerCoeff η d := by unfold outerCoeff; positivity
  unfold velocityEnvelope
  apply (planeEnvelope_bound (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) hb hv hq _ _).trans
  apply ENNReal.ofReal_le_ofReal
  unfold doubleDropCoeff singleDropCoeff
  exact le_of_eq (by ring)


/-- The actual polar integrand vanishes outside the region covered by
the spatial and kinetic comparisons. -/
theorem velocityPolar_le_envelope {D σ p η t : ℝ} {l : ℕ} (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (hp : 5 < p) {γ : ℝ} (hd : degree p γ σ l < η)
    (hη₀ : 0 ≤ η) (hη : η < 1) (ht : η = 0 ∨ t ≠ 1)
    (x v q : Vel) {r : ℝ} {e : Vel} (hr : 0 < r) (he : ‖e‖ = 1) :
    velocityPolar D σ p γ l t x v q r e ≤
      ENNReal.ofReal (exchangedCoeff D σ p l * velocityFactor p γ v q) *
      velocityEnvelope (m p) (degree p γ σ l) η t x v q r e := by
  by_cases h : bracket (v + q) < bracket v / 2 ∧ ‖q‖ ≤ ‖v + r • e - v‖ ∧
      ⟪v + r • e - v, q⟫ = 0
  · obtain ⟨h₁, h₂, h₃⟩ := h
    have hv := (velocity_drop h₃ h₁).1.trans h₂
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one] at hv
    apply (velocityPolar_le hD hσ (by linarith : 0 ≤ p) γ l t x hr he h₃ h₁ h₂).trans
    rw [ENNReal.ofReal_mul (mul_nonneg (exchangedCoeff_nonneg hD σ p l)
      (velocityFactor_pos p γ v q).le)]
    exact mul_le_mul_right (velocityRemainder_envelope (by unfold m; linarith : 2 < m p)
      hd hη₀ hη ht x v q e he hv) _
  · simp only [velocityPolar, velocityDensity, velocityTerm, ite_eq_right h, mul_zero, zero_le]


/-- Inner integral of the exchanged velocity variable. The estimate holds
for every q ≠ 0, hence for almost every q in velocity space. -/
theorem velocity_inner {D σ p γ η t : ℝ} {l : ℕ} (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (hp : 5 < p) (hd : degree p γ σ l < η) (hη₀ : 0 ≤ η) (hη : η < 1)
    (ht : η = 0 ∨ t ≠ 1) (x v : Vel) {q : Vel} (hq : q ≠ 0) :
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ e, velocityPolar D σ p γ l t x v q r e ∂azimuth q) ≤
      ENNReal.ofReal (exchangedCoeff D σ p l * velocityFactor p γ v q *
        (doubleDropCoeff (m p) (degree p γ σ l) * H t x (v + q) ^ (-m p) +
          singleDropCoeff (m p) (degree p γ σ l) η *
            radialGain η (bracket x) |1 - t| (bracket v))) := by
  have hm : 2 < m p := by unfold m; linarith
  rw [ENNReal.ofReal_mul (mul_nonneg (exchangedCoeff_nonneg hD σ p l)
    (velocityFactor_pos p γ v q).le)]
  apply le_trans _ (mul_le_mul_right (velocityEnvelope_bound hm hd hη t x v hq) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_azimuth q] with e he
  exact velocityPolar_le_envelope hD hσ hp hd hη₀ hη ht x v q hr he.1

end Boltzmann.Geometry
