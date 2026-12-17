module

public import Boltzmann.Geometry.AngularMajorant
public import Boltzmann.Geometry.Kinetic

/-!
# Spatial drop without velocity drop

Section 3, `eq:large`. After absorbing the angular singularity we use the
disk integral in two ways. Its trivial bound is uniform. When the partner
speed is small, its inverse-square bound gains enough spatial decay to
compensate for the large speed of the principal particle.

Equation (3.3) (`eq:large`). See `Geometry.spatialConstant_nonneg` and
`Geometry.spatial_estimate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped ENNReal

/-- Angular integral remaining in the region of large spatial decrease. -/
def spatialIntegral (μ : Measure ℝ) (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) : ℝ≥0∞ :=
  ∫⁻ ρ, ∫⁻ ω, spatialTerm p γ l t x v z ρ ω ∂azimuth (z - v) ∂μ

/-- The plane integral keeps one angular Jacobian after paying the density. -/
theorem spatialIntegral_le_disk {s p σ D : ℝ} {A : AngularLaw s true}
    (hd : DensityBound A σ D) (hD : 0 ≤ D) (hp : 5 < p) (hσ : σ < 1)
    (γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) :
    spatialIntegral A.μ p γ l t x v z ≤
      ENNReal.ofReal (D * spatialCoeff p * kinetic p γ l v z) *
        disk (m p) ((1 - t) * ‖z - v‖) (z - v) (Y t x v) := by
  apply (angular_density_le hd (z - v) (spatialTerm p γ l t x v z)).trans
  rw [disk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun ρ hρ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [spatialTerm]
  split
  · have hc : 0 ≤ spatialCoeff p := by unfold spatialCoeff; positivity
    have hk := kinetic_nonneg p γ l v z
    have hb := bracket_pos (Y t x v + ((1 - t) * ‖z - v‖) • ρ • ω)
    have he : H t x (v + jump v z ρ ω) =
        bracket (Y t x v + ((1 - t) * ‖z - v‖) • ρ • ω) := by
      simp only [H, Y, jump, smul_add, smul_smul, add_assoc, mul_assoc]
    have he' : 0 ≤ ρ := hρ.1.le
    rw [he, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (D * spatialCoeff p * kinetic p γ l v z) *
          ((ρ ^ (-1 - 2 * σ) * ρ ^ m p) *
            bracket (Y t x v + ((1 - t) * ‖z - v‖) • ρ • ω) ^ (-m p)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (density_absorbed hp hσ hρ) (by positivity)
  · simp


/-- With small partner speed, the disk estimate buys the factor E/V. -/
theorem disk_spatial {b η t : ℝ} {x v z : Vel} (hb : 2 < b) (hη : 0 ≤ η)
    (hx : bracket x ≤ 4 * (|1 - t| * ‖z - v‖)) :
    disk b ((1 - t) * ‖z - v‖) (z - v) (Y t x v) ≤
      ENNReal.ofReal ((1 + planeMass b) * ((16 * E η t x v + 2 * bracket z) / bracket v)) := by
  have hx' := bracket_pos x
  have hv := bracket_pos v
  have ht : (1 - t) * ‖z - v‖ ≠ 0 := by
    rw [← abs_pos, abs_mul, abs_norm]
    linarith
  have he : z - v ≠ 0 := fun e => ht (by rw [e, norm_zero, mul_zero])
  apply (disk_estimate hb ht he _).trans
  have ht' := pow_pos (abs_pos.mpr ht) 2
  rw [sq_abs] at ht'
  apply ENNReal.ofReal_le_ofReal
  have h₁ : 1 / ((1 - t) * ‖z - v‖) ^ 2 ≤ 16 * bracket x ^ (η - 2) := by
    have hh := pow_le_pow_left₀ hx'.le hx 2
    rw [mul_pow, mul_pow, sq_abs, ← mul_pow] at hh
    calc
      _ ≤ 16 * bracket x ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hx'.le, Real.rpow_two, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ ht' (by positivity)).mpr (by linarith)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket x) (by linarith)
  have h₂ : 1 / ((1 - t) * ‖z - v‖) ^ 2 ≤
      (16 * E η t x v + 2 * bracket z) / bracket v := by
    refine h₁.trans ((le_div_iff₀ hv).mpr ?_)
    linarith [spatial_le_E η t x v, bracket_pos z]
  have hm := planeMass_nonneg b
  rw [div_eq_mul_one_div]
  exact mul_le_mul (by linarith) h₂ (by positivity) (by positivity)


/-- Angular contribution to the constant of the spatial-drop estimate. -/
def spatialConstant (D p : ℝ) : ℝ := D * spatialCoeff p * (1 + planeMass (m p))

/-- Nonnegativity of the spatial-drop constant. -/
theorem spatialConstant_nonneg {D : ℝ} (hD : 0 ≤ D) (p : ℝ) :
    0 ≤ spatialConstant D p := by
  have hm := planeMass_nonneg (m p)
  unfold spatialConstant spatialCoeff
  positivity

/-- Spatial-drop contribution to the large-jump integral, non-cutoff case. -/
theorem spatial_estimate {s p γ σ D η : ℝ} {l : ℕ} {A : AngularLaw s true}
    (hd : DensityBound A σ D) (hD : 0 ≤ D) (hp : 5 < p) (hσ : σ < 1)
    (hη : 0 ≤ η) (hγ : -3 < γ) (hγ' : γ ≤ 1) (ha : 3 < p - γ - (l : ℝ))
    (t : ℝ) (x v : Vel) :
    jumpIntegral A.μ v (spatialTerm p γ l t x v) ≤
      ENNReal.ofReal (spatialConstant D p * (kineticCoeff p γ l * E η t x v)) := by
  have hm : 2 < m p := by unfold m; linarith
  have hc : 0 ≤ D * spatialCoeff p := by unfold spatialCoeff; positivity
  have hc' := spatialConstant_nonneg hD p
  have he := one_le_E η t x v
  have h₀ (z : Vel) : spatialIntegral A.μ p γ l t x v z ≤
      ENNReal.ofReal (spatialConstant D p * kinetic p γ l v z) := by
    apply (spatialIntegral_le_disk hd hD hp hσ γ l t x v z).trans
    apply (mul_le_of_le_one_right' (disk_le_one (by linarith : 0 ≤ m p) _ _ _)).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (kinetic_nonneg _ _ _ _ _)
    exact le_mul_of_one_le_right hc (by linarith [planeMass_nonneg (m p)])

  refine kinetic_estimate hp hγ hγ' ha he hc' h₀ fun z => ?_
  by_cases hu : bracket v ≤ 2 * bracket z
  · apply (h₀ z).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hc'
    exact le_mul_of_one_le_right (kinetic_nonneg _ _ _ _ _)
      ((one_le_div (bracket_pos _)).mpr (by linarith))
  by_cases hx : bracket x ≤ 4 * (|1 - t| * ‖z - v‖)
  · apply (spatialIntegral_le_disk hd hD hp hσ γ l t x v z).trans
    apply (mul_le_mul_right (disk_spatial hm hη hx) _).trans
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (kinetic_nonneg _ _ _ _ _))]
    apply ENNReal.ofReal_le_ofReal
    unfold spatialConstant
    exact le_of_eq (by ring)
  · simp [spatialTerm, hx, hu]

end Boltzmann.Geometry
