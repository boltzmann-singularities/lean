module

public import Boltzmann.Geometry.VelocityInner

/-!
# Velocity drop, integration in the jump

Section 3, `eq:large`. After the plane integral we apply `eq:conv` in
the variable v+q to the term where both brackets decrease. The other
term uses only the integrability of the velocity tail and the pointwise
comparison with E.

Equation (3.3) (`eq:large`). See `Geometry.velocityCoeff_nonneg` and
`Geometry.velocity_estimate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Integrating a linear combination of W and the velocity tail after translation. -/
theorem shifted_weight_bound {p t a b : ℝ} (hp : 3 < p) (ht : |1 - t| ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x v : Vel) :
    (∫⁻ q, ENNReal.ofReal (a * W p t x (v + q) + b * bracket (v + q) ^ (-p))) ≤
      ENNReal.ofReal (a * (convCoeff p * bracket x ^ (-p)) + b * tailMass p) := by
  have h : IntegralBound (fun z : Vel => bracket z ^ (-p)) (tailMass p) volume :=
    ⟨integrable_bracket_rpow_neg hp, le_rfl⟩
  rw [lintegral_add_left_eq_self
    (fun z : Vel => ENNReal.ofReal (a * W p t x z + b * bracket z ^ (-p))) v]
  refine (((W_bound hp ht x).const_mul ha).add (h.const_mul hb)).lintegral fun z => ?_
  have hv := bracket_pos z
  have hh : 0 < H t x z := bracket_pos _
  unfold W
  positivity

/-- A spatial power from the convolution compensates the full kinetic growth. -/
theorem convolution_power_le_E {p γ η : ℝ} (hp : 5 < p) (hγ : γ ≤ 1) (hη₀ : 0 ≤ η)
    (t : ℝ) (x v : Vel) :
    bracket v ^ γ * bracket x ^ (-p) ≤ E η t x v := by
  have hx := bracket_pos x
  have hv := bracket_pos v
  apply le_trans _ (spatial_le_E η t x v)
  exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) hγ).trans_eq
    (Real.rpow_one _)) (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _)
      (by linarith)) (by positivity) hv.le


/-- Integration in the outer variable after applying the inner estimate. -/
theorem velocity_outer {p γ η t C a b : ℝ} (hp : 5 < p) (hγ : γ ≤ 1)
    (hη₀ : 0 ≤ η) (hη : η < 1) (ht : |1 - t| ≤ 1)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (x v : Vel) :
    (∫⁻ q, ENNReal.ofReal (C * velocityFactor p γ v q *
      (a * H t x (v + q) ^ (-m p) + b * radialGain η (bracket x) |1 - t| (bracket v)))) ≤
      ENNReal.ofReal (C * (a * convCoeff p + 4 * b * tailMass p) * E η t x v) := by
  have hx := bracket_pos x
  have hv := bracket_pos v
  have hg : 0 ≤ radialGain η (bracket x) |1 - t| (bracket v) := by
    unfold radialGain
    positivity
  have ha' : 0 ≤ C * a * bracket v ^ γ := by positivity
  have hb' : 0 ≤ C * b * (bracket v ^ γ * radialGain η (bracket x) |1 - t| (bracket v)) :=
    by positivity
  have hi := shifted_weight_bound (by linarith : 3 < p) ht ha' hb' x v
  refine le_trans (le_of_eq ?_) (hi.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine lintegral_congr fun q => ?_
    unfold velocityFactor W
    congr 1
    ring
  · have h₁ := mul_le_mul_of_nonneg_left (convolution_power_le_E hp hγ hη₀ t x v)
      (mul_nonneg (mul_nonneg hC ha) (convCoeff_nonneg p))
    have h₂ := mul_le_mul_of_nonneg_left (radialGain_le_E hγ hη hη₀ t x v)
      (mul_nonneg (mul_nonneg hC hb) (tailMass_nonneg p))
    linarith only [h₁, h₂]

/-- Overall coefficient for the velocity-drop term. -/
def velocityCoeff (D σ p γ η : ℝ) (l : ℕ) : ℝ :=
  exchangedCoeff D σ p l * (doubleDropCoeff (m p) (degree p γ σ l) * convCoeff p +
    4 * singleDropCoeff (m p) (degree p γ σ l) η * tailMass p)


/-- Nonnegativity of the velocity-drop coefficient. -/
theorem velocityCoeff_nonneg {D p γ σ η : ℝ} {l : ℕ} (hD : 0 ≤ D) (hp : 5 < p)
    (hd : degree p γ σ l < η) (hη : η < 1) : 0 ≤ velocityCoeff D σ p γ η l := by
  have h₁ := doubleDropCoeff_nonneg (show degree p γ σ l < m p by unfold m; linarith)
  have h₂ := singleDropCoeff_nonneg hd (m p)
  have h₃ := exchangedCoeff_nonneg hD σ p l
  have h₄ := convCoeff_nonneg p
  have h₅ := tailMass_nonneg p
  unfold velocityCoeff
  positivity

/-- Velocity-drop contribution to the large-jump estimate. The angular
restriction has already been discarded on this region. -/
theorem velocity_estimate {s D σ p γ η t : ℝ} {l : ℕ} {A : AngularLaw s true}
    (hμ : DensityBound A σ D) (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (hp : 5 < p) (hγ : γ ≤ 1) (hd : degree p γ σ l < η)
    (hη₀ : 0 ≤ η) (hη : η < 1) (ht : |1 - t| ≤ 1) (ht' : η = 0 ∨ t ≠ 1) (x v : Vel) :
    jumpIntegral A.μ v (velocityJump p γ l t x v) ≤
      ENNReal.ofReal (velocityCoeff D σ p γ η l * E η t x v) := by
  apply (velocity_exchange hμ p γ l t x v).trans
  have h₁ := doubleDropCoeff_nonneg (show degree p γ σ l < m p by unfold m; linarith)
  have h₂ := singleDropCoeff_nonneg hd (m p)
  apply le_trans _ (velocity_outer hp hγ hη₀ hη ht (exchangedCoeff_nonneg hD σ p l)
    h₁ h₂ x v)
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : Vel)] with q hq
  exact velocity_inner hD hσ hp hd hη₀ hη ht' x v hq

end Boltzmann.Geometry
