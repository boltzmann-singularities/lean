module

public import Boltzmann.Construction.Dissipation

/-!
# Odd terms in the fixed collision sample

Section 4, Proposition 3 (`prop:uniform`), `eq:principal` and `eq:cross`.
Reflection of the auxiliary ball sample preserves the product measure,
fixes the relative velocity and the angle and reverses the displacement.
Consequently every linear Taylor term integrates to zero on any angular
cut depending on the first two variables.

See `Fixed.integral_offset_linear` and `Fixed.integral_offset_linear'`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fixed
open MeasureTheory Set

/-- Reverse only the last component of a fixed collision sample. -/
def reflectSample : Sample ≃ᵐ Sample :=
  (MeasurableEquiv.refl Vel).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg Vel))

/-- Reflection preserves the fixed collision law. -/
theorem preserve_reflectSample (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving reflectSample (sampleLaw μ) (sampleLaw μ) :=
  (MeasurePreserving.id volume).prod ((MeasurePreserving.id μ).prod
    (preserve_ballLaw (LinearIsometryEquiv.neg ℝ)))

/-- The azimuthal direction changes sign even under the convention
used for points on the exceptional axis. -/
theorem tangentDir_neg_right (e y : Vel) : tangentDir e (-y) = -tangentDir e y := by
  rw [tangentDir, inner_neg_right, neg_div, neg_smul,
    show -y - -(((inner ℝ e y) / ‖e‖ ^ 2) • e) = -(y - ((inner ℝ e y) / ‖e‖ ^ 2) • e) by abel]
  simp only [tangentDir, NormedSpace.normalize, norm_neg, smul_neg]

/-- Reflection reverses the displacement. -/
theorem offset_reflectSample (u : Sample) : offset (reflectSample u) = -offset u := by
  change (‖u.1‖ * u.2.1) • tangentDir u.1 (-u.2.2) = _
  rw [tangentDir_neg_right, smul_neg]
  rfl


/-- Odd terms integrate to zero on any set specified by the relative
velocity and angle. -/
theorem integral_reflect_odd (μ : Measure ℝ) [SFinite μ] (F : Sample → ℝ)
    (S : Set (Vel × ℝ)) (hF : ∀ u, F (reflectSample u) = -F u) :
    (∫ u in {u : Sample | (u.1, u.2.1) ∈ S}, F u ∂sampleLaw μ) = 0 := by
  let U := {u : Sample | (u.1, u.2.1) ∈ S}
  have hS : reflectSample ⁻¹' U = U := rfl
  have he := setIntegral_map_equiv (μ := sampleLaw μ) reflectSample F U
  rw [(preserve_reflectSample μ).map_eq, hS] at he
  simp_rw [hF, integral_neg] at he
  change (∫ u in U, F u ∂sampleLaw μ) = 0
  linarith

/-- Cancellation of a linear Taylor correction with arbitrary radial multiplier. -/
theorem integral_offset_linear (μ : Measure ℝ) [SFinite μ]
    (F : Vel → ℝ → ℝ) (b : Vel →L[ℝ] ℝ) (S : Set (Vel × ℝ)) :
    (∫ u in {u : Sample | (u.1, u.2.1) ∈ S}, F u.1 u.2.1 * b (offset u) ∂sampleLaw μ) = 0 := by
  apply integral_reflect_odd μ _ S
  intro u
  rw [offset_reflectSample, map_neg, mul_neg]
  rfl

/-- Specialisation to the small-jump set of `eq:principal`. -/
theorem integral_offset_linear' (μ : Measure ℝ) [SFinite μ]
    (F : Vel → ℝ → ℝ) (b : Vel →L[ℝ] ℝ) (δ : ℝ) (x v : Vel) :
    (∫ u in smallSamples δ x v, F u.1 u.2.1 * b (offset u) ∂sampleLaw μ) = 0 :=
  integral_offset_linear μ F b {a | 0 < a.2 ∧ ‖a.1‖ * a.2 ≤ δ * Geometry.L x v}

end Boltzmann.Fixed
