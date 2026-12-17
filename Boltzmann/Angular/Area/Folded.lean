module

public import Boltzmann.Angular.Area.Integration
public import Boltzmann.Angular.Examples
public import Boltzmann.Collision.Operator

/-!
# The original folded differential cross section

In §1, `eq:boltz` (1.1), the angular factor is b(cos θ) times surface area.
The theorem `AngularLaw.lintegral_folded` expresses this same measure
using ρ = tan(θ/2) and a probability average over the azimuth, as in §2
`eq:change`. No angular mass bound is needed.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Area
open scoped ENNReal Real RealInnerProductSpace

/-- The half-angle tangent parametrises the outgoing direction. -/
theorem polar_angle (e ω : Vel) (r : ℝ) :
    polar e (angle r) ω = scatter e r ω := by
  have h : 0 < 1 + r ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr h
  rw [polar, scatter, angle, Real.cos_two_mul, Real.sin_two_mul,
    Real.cos_arctan, Real.sin_arctan]
  congr 2 <;> field_simp <;> rw [Real.sq_sqrt h.le]
  ring

/-- Dotting the outgoing unit vector with the incoming unit vector gives
exactly the cosine appearing in the differential cross section. -/
theorem inner_polar {e ω : Vel} (he : ‖e‖ = 1) (hw : ⟪e,ω⟫ = 0) (θ : ℝ) :
    ⟪e, polar e θ ω⟫ = Real.cos θ := by
  simp only [polar, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, hw, one_pow, mul_one, mul_zero, add_zero]

namespace AngularLaw
variable {s : ℝ} {N : Bool} (A : AngularLaw s N) {e : Vel}

/-- Surface-area density times folded cross section, with explicit
extension by zero outside the physical interval. -/
theorem folded_weight {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) π) :
    ENNReal.ofReal (2 * π * Real.sin θ) * ENNReal.ofReal (A.folded (Real.cos θ)) =
      (Ioc (0 : ℝ) (π/2)).indicator (fun θ => ENNReal.ofReal (A.β θ)) θ := by
  have hs := Real.sin_nonneg_of_mem_Icc hθ
  by_cases h : θ ∈ Ioc (0 : ℝ) (π/2)
  · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity),
      mul_right_comm, A.folded_eq h]
  rw [indicator_of_notMem h]
  rcases hθ.1.eq_or_lt with hz | hz
  · simp [← hz]
  · have hπ := Real.pi_pos
    have hlt : π / 2 < θ := lt_of_not_ge (fun hu => h ⟨hz, hu⟩)
    have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [hθ.2])
    rw [folded, ite_eq_right (fun hh => hneg.not_ge hh.1), ENNReal.ofReal_zero, mul_zero]

/-- The cross section and an observable on the outgoing direction in
the sphere coordinates, at a fixed polar angle. -/
theorem folded_at (he : ‖e‖ = 1) (F : Vel → ℝ≥0∞) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) π) :
    ENNReal.ofReal (2 * π * Real.sin θ) *
      (∫⁻ ω, ENNReal.ofReal (A.folded ⟪e, polar e θ ω⟫) *
        F (polar e θ ω) ∂azimuth e) =
    (Ioc (0 : ℝ) (π/2)).indicator
      (fun θ => ENNReal.ofReal (A.β θ) * ∫⁻ ω, F (scatter e (rho θ) ω) ∂azimuth e) θ := by
  have h : (fun ω => ENNReal.ofReal (A.folded ⟪e, polar e θ ω⟫) * F (polar e θ ω))
      =ᵐ[azimuth e] (fun ω => ENNReal.ofReal (A.folded (Real.cos θ)) * F (polar e θ ω)) := by
    filter_upwards [ae_azimuth e] with ω hω
    rw [inner_polar he hω.2]
  rw [lintegral_congr_ae h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    A.folded_weight hθ]
  by_cases hmem : θ ∈ Ioc (0 : ℝ) (π/2)
  · have hp (ω : Vel) : polar e θ ω = scatter e (rho θ) ω := by
      rw [← polar_angle, angle_rho hmem]
    simp only [indicator_of_mem hmem, hp]
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul]

/-- Exact surface-area identity for every measurable nonnegative
observable. Testing by indicators gives equality of the folded angular
measures, including arbitrary physical-angle restrictions. -/
theorem lintegral_folded (he : ‖e‖ = 1) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (A.folded ⟪e,z.val⟫) * F z.val ∂(volume : Measure Vel).toSphere) =
      ∫⁻ r, (∫⁻ ω, F (scatter e r ω) ∂azimuth e) ∂A.μ := by
  have hm : Measurable (fun z => ENNReal.ofReal (A.folded ⟪e,z⟫) * F z) :=
    (A.measurable_folded.comp (continuous_const.inner continuous_id).measurable).ennreal_ofReal.mul hF
  have hr : Measurable (fun r => ∫⁻ ω, F (scatter e r ω) ∂azimuth e) :=
    (hF.comp (show Measurable (fun z : ℝ × Vel => scatter e z.1 z.2)
      by unfold scatter; fun_prop)).lintegral_prod_right'
  rw [lintegral_sphere he hm, μ, lintegral_map hr measurable_rho, thetaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ A.measurable.ennreal_ofReal
      (g := fun θ => ∫⁻ ω, F (scatter e (rho θ) ω) ∂azimuth e) (hr.comp measurable_rho)]
  have hsub : Ioc (0 : ℝ) (π/2) ⊆ Icc 0 π := fun _ h =>
    ⟨h.1.le, h.2.trans (by linarith [Real.pi_pos])⟩
  have hh := setLIntegral_congr_fun (μ := volume) measurableSet_Icc
    (f := fun θ => ENNReal.ofReal (2 * π * Real.sin θ) *
      (∫⁻ ω, ENNReal.ofReal (A.folded ⟪e, polar e θ ω⟫) * F (polar e θ ω) ∂azimuth e))
    (g := (Ioc (0 : ℝ) (π/2)).indicator
      (fun θ => ENNReal.ofReal (A.β θ) * ∫⁻ ω, F (scatter e (rho θ) ω) ∂azimuth e))
    (s := Icc (0 : ℝ) π) (fun _ h => A.folded_at he F h)
  rw [hh, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub]
  rfl

end AngularLaw
end Boltzmann
