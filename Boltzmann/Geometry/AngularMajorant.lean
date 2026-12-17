module

public import Boltzmann.Geometry.LargeDefs
public import Boltzmann.Geometry.PlaneTail

/-!
# Angular density and the spatial-drop plane integral

Section 3, `eq:large` (3.3). `angular_density_le` incorporates the non-cutoff
density into the integrand. In the case H' < H/2 the full power ρᵐ
absorbs this density with one factor of ρ to spare. This factor is
exactly the planar Jacobian, giving `disk_estimate` with no loss in
the exponent.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped ENNReal

/-- The pointwise bound on the half-angle density used for both changes
of variables in the proof of the large-jump estimate. -/
def DensityBound {s : ℝ} (A : AngularLaw s true) (σ D : ℝ) : Prop :=
  ∀ᵐ ρ ∂volume.restrict (Ioc (0 : ℝ) 1), A.density ρ ≤ D * ρ ^ (-1 - 2 * σ)

/-- Insert the non-cutoff density as a multiplier for a nonnegative integrand.
No prior integrability or measurability of that integrand is needed. -/
theorem angular_density_le {s σ D : ℝ} {A : AngularLaw s true} (hd : DensityBound A σ D)
    (e : Vel) (F : ℝ → Vel → ℝ≥0∞) :
    (∫⁻ ρ, ∫⁻ ω, F ρ ω ∂azimuth e ∂A.μ) ≤ ∫⁻ ρ in Ioc (0 : ℝ) 1,
      ∫⁻ ω, ENNReal.ofReal (D * ρ ^ (-1 - 2 * σ)) * F ρ ω ∂azimuth e := by
  rw [A.μ_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    A.measurable_density.ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine lintegral_mono_ae ?_
  filter_upwards [hd] with ρ hρ
  rw [Pi.mul_apply, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ) _

/-- After paying the density of the angular law there is at least one
power of ρ left for the two-dimensional polar Jacobian. -/
theorem density_absorbed {p σ ρ : ℝ} (hp : 5 < p) (hσ : σ < 1)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) : ρ ^ (-1 - 2 * σ) * ρ ^ m p ≤ ρ := by
  rw [← Real.rpow_add hρ.1]
  exact (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2
    (show 1 ≤ -1 - 2 * σ + m p by unfold m; linarith)).trans_eq (Real.rpow_one _)

/-- The disk integral that remains after absorbing the density. -/
def disk (b τ : ℝ) (e y : Vel) : ℝ≥0∞ :=
  ∫⁻ ρ in Ioc (0 : ℝ) 1, ∫⁻ ω, ENNReal.ofReal
    (ρ * bracket (y + τ • ρ • ω) ^ (-b)) ∂azimuth e

/-- Uniform control for small τ. -/
theorem disk_le_one {b : ℝ} (hb : 0 ≤ b) (τ : ℝ) (e y : Vel) : disk b τ e y ≤ 1 := by
  have h : disk b τ e y ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ _ : Vel, (1 : ℝ≥0∞) ∂azimuth e := by
    refine setLIntegral_mono' measurableSet_Ioc fun ρ hρ => lintegral_mono fun ω => ?_
    apply ENNReal.ofReal_le_one.mpr
    exact (mul_le_of_le_one_right hρ.1.le (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_bracket _) (by linarith))).trans hρ.2
  simpa [Real.volume_Ioc] using h

/-- The two-dimensional integral gains the inverse square of τ. -/
theorem disk_estimate {b τ : ℝ} {e : Vel} (hb : 2 < b) (hτ : τ ≠ 0) (he : e ≠ 0)
    (y : Vel) : disk b τ e y ≤ ENNReal.ofReal (planeMass b / τ ^ 2) := by
  have hτ' := pow_pos (abs_pos.mpr hτ) 2
  rw [sq_abs] at hτ'
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hτ').ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hτ'.le, mul_div_cancel₀ _ hτ'.ne', disk,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono_set (Ioc_subset_Ioi_self)) ?_
  refine le_trans ?_ (lintegral_plane_tail hb he τ y)
  refine lintegral_mono fun ρ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => by rw [← ENNReal.ofReal_mul hτ'.le, mul_left_comm]

end Boltzmann.Geometry
